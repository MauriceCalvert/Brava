const { spawn } = require("node:child_process");
const { randomBytes } = require("node:crypto");
const { connect } = require("node:net");
const path = require("node:path");

function suspendedStacks(output) {
  const tasks = [];
  let task;
  for (const line of output.split(/\r?\n/)) {
    const header = /^Task (\d+) (ready|blocked)(?: \(([^)]+)\))?$/.exec(line);
    if (header) {
      const [, id, state, reason] = header;
      task = { name: `Brava task ${id} (${reason ? `${state} on ${reason}` : state})`, frames: [] };
      tasks.push(task);
      continue;
    }
    if (line.startsWith("Task ")) task = undefined;
    const item = /^  #\d+ (.+)$/.exec(line);
    if (!task || !item) continue;
    const site = /^(.*) at (.+):(\d+)$/.exec(item[1]);
    if (site) {
      const [, name, file, number] = site;
      task.frames.push({ name, source: { path: file, name: path.basename(file) }, line: Number(number), column: 1 });
    } else {
      task.frames.push({ name: item[1], line: 0, column: 0 });
    }
  }
  return tasks.filter(({ frames }) => frames.length > 0);
}

function sourceFrame(frame) {
  const source = frame.source?.path?.replace(/\\/g, "/").toLowerCase();
  return source && !frame.name.includes("brava_rt_") &&
    !/\/llvm_compiler\/(?:runtime_debug_build\/)?runtime\//.test(source);
}

// Bridge LLDB's DAP transport to the editor, routing expressions through Brava.
class BravaDebugAdapter {
  constructor(executable, env, events, cwd, backend = "lldb-dap", debugMode = false) {
    this.events = events;
    this.onDidSendMessage = events.event;
    this.sequence = 0;
    this.adapterSequence = 0;
    this.buffer = Buffer.alloc(0);
    this.exceptionRequests = new Set();
    this.adapterRequests = new Map();
    this.reverseRequests = new Map();
    this.scriptedSources = new Set();
    this.consoleReplies = new Map();
    this.localScopes = new Map();
    this.taskThreads = new Map();
    this.taskFrames = new Set();
    this.taskId = 0x70000000;
    this.debugMode = debugMode;
    this.backend = backend;
    const codeLLDB = backend === "codelldb";
    const args = codeLLDB ? ["--port", "0", "--settings", '{"consoleMode":"evaluate"}'] : ["--no-lldbinit"];
    const adapterEnv = codeLLDB ? { ...env, RUST_LOG: "codelldb=debug,codelldb::=warn" } : env;
    this.child = spawn(executable, args, { env: adapterEnv, cwd, windowsHide: true });
    if (codeLLDB) {
      this.connectCodeLLDB();
    } else {
      this.input = this.child.stdin;
      this.child.stdout.on("data", (chunk) => this.receive(chunk));
      this.child.stderr.on("data", (chunk) => this.output(chunk.toString("utf8")));
      this.input.on("error", (error) => this.output(error.message + "\n"));
    }
    this.child.on("error", (error) => this.output(error.message + "\n"));
    this.child.on("close", (code) => {
      clearTimeout(this.startup);
      this.socket?.destroy();
      if (code) {
        this.output(backend + " exited with code 0x" + (code >>> 0).toString(16) + "\n");
      }
      this.send({ type: "event", event: "terminated" });
    });
  }

  connectCodeLLDB() {
    this.pending = [];
    this.startup = setTimeout(() => {
      this.output("CodeLLDB did not open a local DAP connection.\n");
      this.child.kill();
    }, 20000);
    let log = "";
    this.child.stdout.on("data", (chunk) => this.output(chunk.toString("utf8")));
    this.child.stderr.on("data", (chunk) => {
      const text = chunk.toString("utf8");
      if (this.socket) {
        this.output(text);
        return;
      }
      log = (log + text).slice(-8192);
      const endpoint = /DEBUG codelldb\] Listening on 127\.0\.0\.1:(\d+)\r?\n/.exec(log);
      if (!endpoint) {
        return;
      }
      this.socket = connect({ host: "127.0.0.1", port: Number(endpoint[1]) });
      this.socket.on("connect", () => {
        clearTimeout(this.startup);
        this.input = this.socket;
        for (const frame of this.pending.splice(0)) {
          this.input.write(frame);
        }
      });
      this.socket.on("data", (chunk) => this.receive(chunk));
      this.socket.on("error", (error) => {
        this.output(error.message + "\n");
        this.child.kill();
      });
    });
  }

  send(message) {
    const seq = ++this.sequence;
    if (message.type === "request") {
      this.reverseRequests.set(seq, message.seq);
    }
    this.events.fire({ ...message, seq });
  }

  output(output) {
    this.send({ type: "event", event: "output", body: { category: "stderr", output } });
  }

  receive(chunk) {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    for (;;) {
      const end = this.buffer.indexOf("\r\n\r\n");
      if (end < 0) {
        return;
      }
      const header = this.buffer.toString("ascii", 0, end);
      const match = /(?:^|\r\n)Content-Length: (\d+)(?:\r\n|$)/i.exec(header);
      if (!match) {
        this.output("Malformed LLDB adapter message header.\n");
        this.child.kill();
        return;
      }
      const start = end + 4;
      const stop = start + Number(match[1]);
      if (stop > this.buffer.length) {
        return;
      }
      let message;
      try {
        message = JSON.parse(this.buffer.toString("utf8", start, stop));
      } catch (error) {
        this.output("Invalid LLDB adapter message: " + error.message + "\n");
        this.child.kill();
        return;
      }
      this.buffer = this.buffer.subarray(stop);
      this.adapterMessage(message);
    }
  }

  adapterMessage(message) {
    if (message.type === "event" && message.event === "output" && message.body?.category === "console") {
      const prefix = "Brava DAP ";
      let consoleOutput = (this.consoleTail || "") + message.body.output;
      const lastLine = consoleOutput.lastIndexOf("\n") + 1;
      const tail = consoleOutput.slice(lastLine);
      this.consoleTail = "";
      // CodeLLDB may send one command reply in several output events.
      if (tail && (prefix.startsWith(tail) || tail.startsWith(prefix))) {
        this.consoleTail = tail;
        consoleOutput = consoleOutput.slice(0, lastLine);
      }
      const output = consoleOutput.replace(/^Brava DAP ([0-9a-f]{32}) ([^\r\n]+)\r?\n/gm, (line, token, encoded) => {
        const request = this.consoleReplies.get(token);
        if (!request) {
          return line;
        }
        try {
          request.reply = JSON.parse(encoded);
        } catch {
          request.reply = { success: false, text: "CodeLLDB returned an invalid Brava command result." };
        }
        if (request.response) {
          this.adapterMessage(request.response);
        }
        return "";
      });
      if (!output) {
        return;
      }
      message.body.output = output;
    }
    if (message.type === "response") {
      const request = this.adapterRequests.get(message.request_seq);
      if (request?.token && message.success && !request.reply) {
        // CodeLLDB sends the console result and the DAP acknowledgement
        // separately. Either can arrive first.
        request.response = message;
        request.timer = setTimeout(() => {
          request.reply = { success: false, text: "CodeLLDB returned no Brava command result." };
          this.adapterMessage(message);
        }, 2000);
        return;
      }
      this.adapterRequests.delete(message.request_seq);
      if (request) {
        message.request_seq = request.client;
        if (request.token) {
          clearTimeout(request.timer);
          this.consoleReplies.delete(request.token);
          if (request.reply?.success) {
            message.body = { result: request.reply.text || "", variablesReference: 0 };
          } else if (message.success) {
            message.success = false;
            message.message = request.reply?.text || "CodeLLDB returned no Brava command result.";
            delete message.body;
          }
        }
        if (request.onResponse) {
          request.onResponse(message);
          return;
        }
      }
    }
    if (message.type === "response" && message.command === "initialize" && message.body) {
      Object.assign(message.body, {
        supportsSetVariable: this.debugMode,
        supportsSetExpression: this.debugMode,
        supportsWriteMemoryRequest: false,
        supportsConditionalBreakpoints: true,
        supportsLogPoints: true,
        supportsEvaluateForHovers: true,
        supportsCompletionsRequest: false,
        supportsExceptionFilterOptions: false,
        exceptionBreakpointFilters: [{ filter: "bravaPanics", label: "Brava panics" }],
      });
    }
    if (message.type === "response" && message.command === "evaluate") {
      const result = message.body?.result;
      if (typeof result === "string" && result.startsWith("error:")) {
        message.success = false;
        message.message = result.trim();
        delete message.body;
      }
    }
    if (message.type === "response" && this.exceptionRequests.delete(message.request_seq)) {
      const id = /Brava panic breakpoint (\d+)/.exec(message.body?.result || "");
      if (message.success) {
        this.panicBreakpoint = id ? Number(id[1]) : undefined;
      }
      message.command = "setExceptionBreakpoints";
      delete message.body;
    }
    if (message.type === "event" && message.event === "stopped") {
      this.stopped = true;
      this.taskProbe = undefined;
      this.taskThreads.clear();
      this.taskFrames.clear();
      this.localScopes?.clear();
      this.panicThread = undefined;
      if (message.body?.hitBreakpointIds?.includes(this.panicBreakpoint)) {
        this.panicThread = message.body.threadId;
        message.body.reason = "exception";
        message.body.description = "Brava panic";
      }
    }
    if (message.type === "event" && message.event === "continued") {
      this.stopped = false;
      this.taskProbe = undefined;
      this.taskThreads.clear();
      this.taskFrames.clear();
      this.localScopes?.clear();
    }
    this.send(message);
  }

  reject(request, message) {
    this.send({ type: "response", request_seq: request.seq, command: request.command, success: false, message });
  }

  handleMessage(message) {
    if (message.type === "response") {
      const original = this.reverseRequests.get(message.request_seq);
      this.reverseRequests.delete(message.request_seq);
      this.forward({ ...message, request_seq: original });
      return;
    }
    const args = message.arguments || {};
    switch (message.command) {
      case "threads":
        if (this.stopped) {
          this.forward(message, (response) => this.includeSuspendedTasks(response));
          return;
        }
        break;
      case "scopes":
        if (this.taskFrames.has(args.frameId)) {
          this.send({ type: "response", request_seq: message.seq, command: message.command, success: true, body: { scopes: [] } });
          return;
        }
        if (this.debugMode) {
          this.forward(message, (response) => {
            for (const scope of response.body?.scopes || []) {
              if (scope.presentationHint === "locals" || /^Locals?$/.test(scope.name)) {
                this.localScopes.set(scope.variablesReference, args.frameId);
              }
            }
            this.send(response);
          });
          return;
        }
        break;
      case "setVariable": {
        const frameId = this.localScopes.get(args.variablesReference);
        this.setScalar(message, args.name, args.value, frameId);
        return;
      }
      case "setExpression":
        this.setScalar(message, args.expression, args.value, args.frameId);
        return;
      case "writeMemory":
        this.reject(message, "Checked Brava assignments are not available.");
        return;
      case "evaluate":
        if (this.taskFrames.has(args.frameId)) {
          this.reject(message, "Watches require a stopped OS thread. This Brava task is suspended.");
          return;
        }
        if (typeof args.expression !== "string") {
          this.reject(message, "Enter a Brava expression.");
          return;
        }
        if (args.context === "repl" && args.expression.trim().startsWith("brava set ")) {
          this.editExpression(message, args.expression.trim().slice(10), args.frameId);
          return;
        }
        if (args.context === "repl" && /^brava (panic|tasks(?: stacks)?)$/.test(args.expression.trim())) {
          message = { ...message, arguments: { ...args, expression: "`" + args.expression.trim() } };
        } else {
          const text = args.context === "repl" ? args.expression.trim().replace(/^brava print\s+/, "") : args.expression;
          const encoded = Buffer.from(text).toString("hex");
          message = { ...message, arguments: { ...args, context: "repl", expression: "`brava print-encoded " + encoded } };
        }
        break;
      case "stackTrace":
        if (this.taskThreads.has(args.threadId)) {
          const [, frames] = this.taskThreads.get(args.threadId);
          const start = args.startFrame || 0;
          this.send({ type: "response", request_seq: message.seq, command: message.command, success: true,
            body: { stackFrames: frames.slice(start, args.levels ? start + args.levels : undefined), totalFrames: frames.length } });
          return;
        }
        if (this.panicThread !== undefined && args.threadId === this.panicThread) {
          const startFrame = args.startFrame || 0;
          const levels = args.levels || undefined;
          const query = { ...message, arguments: { ...args, startFrame: 0, levels: levels && startFrame + levels + 16 } };
          this.forward(query, (trace) => {
            const frames = trace.body?.stackFrames;
            if (frames?.length) {
              const top = Math.max(0, frames.findIndex(sourceFrame));
              const start = top + startFrame;
              trace.body.totalFrames = (trace.body.totalFrames ?? frames.length) - top;
              trace.body.stackFrames = frames.slice(start, levels ? start + levels : undefined);
            }
            this.send(trace);
          });
          return;
        }
        break;
      case "continue":
      case "next":
      case "goto":
      case "pause":
      case "stepIn":
      case "stepOut":
      case "stepBack":
      case "reverseContinue":
        if (this.taskThreads.has(args.threadId)) {
          this.reject(message, "Select a stopped OS thread to control execution. This Brava task is suspended.");
          return;
        }
        break;
      case "restartFrame":
        if (this.taskFrames.has(args.frameId)) {
          this.reject(message, "Select a stopped OS thread to restart a frame. This Brava task is suspended.");
          return;
        }
        break;
      case "exceptionInfo":
        if (this.panicThread !== undefined && args.threadId === this.panicThread) {
          this.send({
            type: "response", request_seq: message.seq, command: message.command, success: true,
            body: { exceptionId: "Brava panic", breakMode: "always", description: "Run 'brava panic' in the Debug Console for the raise details." },
          });
          return;
        }
        break;
      case "setBreakpoints":
        if (this.setSourceBreakpoints(message, args)) {
          return;
        }
        break;
      case "setFunctionBreakpoints":
      case "setInstructionBreakpoints":
      case "setDataBreakpoints":
        if (args.breakpoints?.some((bp) => bp.condition || bp.logMessage)) {
          this.reject(message, "Brava conditions and logpoints require source breakpoints.");
          return;
        }
        break;
      case "setExceptionBreakpoints": {
        const enabled = args.filters?.includes("bravaPanics");
        this.exceptionRequests.add(message.seq);
        message = {
          ...message,
          command: "evaluate",
          arguments: { context: "repl", expression: "`brava panic-stop " + (enabled ? "on" : "off") },
        };
        break;
      }
    }
    this.forward(message);
  }

  setScalar(message, name, value, frameId) {
    if (typeof name !== "string" || typeof value !== "string" || !Number.isInteger(frameId)) {
      this.reject(message, "Select a stopped Brava frame and edit a scalar local.");
      return;
    }
    this.editExpression(message, name + " = " + value, frameId);
  }

  includeSuspendedTasks(response) {
    if (!this.stopped || !response.success || !response.body?.threads) {
      this.send(response);
      return;
    }
    const finish = (reply) => {
      for (const [id, [name]] of this.taskThreads) reply.body.threads.push({ id, name });
      this.send(reply);
    };
    if (this.taskProbe?.complete) {
      finish(response);
      return;
    }
    if (this.taskProbe) {
      this.taskProbe.replies.push(response);
      return;
    }
    const probe = this.taskProbe = { replies: [response], complete: false };
    this.forward({ type: "request", command: "evaluate",
      arguments: { context: "repl", expression: "`brava tasks stacks" },
    }, (result) => {
      if (this.taskProbe !== probe) {
        for (const reply of probe.replies) this.send(reply);
        return;
      }
      for (const { name, frames } of suspendedStacks(result.body?.result || "")) {
        const id = ++this.taskId;
        for (const frame of frames) {
          frame.id = ++this.taskId;
          this.taskFrames.add(frame.id);
        }
        this.taskThreads.set(id, [name, frames]);
      }
      probe.complete = true;
      for (const reply of probe.replies) finish(reply);
      probe.replies = [];
    });
  }

  editExpression(message, assignment, frameId) {
    if (this.taskFrames.has(frameId)) {
      this.reject(message, "Select a stopped OS thread to edit a variable. This Brava task is suspended.");
      return;
    }
    if (!this.debugMode) {
      this.reject(message, "Checked Brava assignments require a debug-mode session.");
      return;
    }
    const encoded = Buffer.from(assignment).toString("hex");
    this.forward({ ...message, command: "evaluate", arguments: {
      context: "repl", frameId, expression: "`brava assign-encoded " + encoded,
    } }, (response) => {
      let edit;
      try {
        edit = JSON.parse(response.body.result.trim().split("\n").at(-1));
        if (typeof edit.value !== "string" || typeof edit.type !== "string") throw new Error();
      } catch {
        this.reject(message, response.message || response.body?.result || "Brava could not apply the assignment.");
        return;
      }
      this.send({ type: "event", event: "output", body: { category: "console", output: assignment + "\n" } });
      this.send({ ...response, command: message.command, body: message.command === "evaluate"
        ? { result: `(${edit.type}) ${edit.value}`, variablesReference: 0 } : edit });
    });
  }

  setSourceBreakpoints(message, args) {
    const source = args.source?.path;
    const breakpoints = args.breakpoints || [];
    const usesPlan = (bp) => bp.condition || bp.logMessage;
    const scripted = breakpoints.some(usesPlan);
    if (!scripted && !this.scriptedSources.has(source)) {
      return false;
    }
    if (!source) {
      this.reject(message, "Brava conditions and logpoints require a source file.");
      return true;
    }
    if (scripted) {
      this.scriptedSources.add(source);
    } else {
      this.scriptedSources.delete(source);
    }
    // Hold a new conditional breakpoint closed while bravac checks it.
    // LLVM never evaluates the user's Brava expression.
    const forwarded = breakpoints.map((bp) => ({
      ...bp, condition: usesPlan(bp) ? "0" : undefined, logMessage: undefined,
    }));
    this.forward({ ...message, arguments: { ...args, breakpoints: forwarded } }, (response) => {
      if (!response.success || !response.body?.breakpoints) {
        this.send(response);
        return;
      }
      const configured = response.body.breakpoints;
      const sites = configured.flatMap((bp, i) => bp.id !== undefined && (bp.verified || bp.instructionReference) ? [{
        id: bp.id,
        line: bp.line || breakpoints[i].line,
        column: bp.column || breakpoints[i].column || 1,
        condition: breakpoints[i].condition || "",
        log: breakpoints[i].logMessage || "",
      }] : []);
      if (!sites.length) {
        this.send(response);
        return;
      }
      const encoded = Buffer.from(JSON.stringify({ source, breakpoints: sites })).toString("hex");
      this.forward({
        type: "request",
        command: "evaluate",
        arguments: { context: "repl", expression: "`brava breakpoints " + encoded },
      }, (result) => {
        let errors;
        try {
          errors = JSON.parse(result.body.result.trim().split("\n").at(-1));
        } catch {
          const diagnosis = result.message || result.body?.result || "Could not configure the Brava breakpoint.";
          errors = Object.fromEntries(sites.map(({ id }) => [id, diagnosis]));
        }
        for (const bp of configured) {
          if (errors[bp.id]) {
            bp.verified = false;
            bp.message = errors[bp.id];
          } else if (sites.some(({ id }) => id === bp.id)) {
            bp.verified = true;
            delete bp.message;
          }
        }
        this.send(response);
      });
    });
    return true;
  }

  forward(message, onResponse) {
    const seq = ++this.adapterSequence;
    if (message.type === "request") {
      const request = { client: message.seq, onResponse };
      this.adapterRequests.set(seq, request);
      if (this.backend === "codelldb" && message.command === "evaluate" && message.arguments.expression.startsWith("`brava ")) {
        request.token = randomBytes(16).toString("hex");
        this.consoleReplies.set(request.token, request);
        const expression = "`brava dap " + request.token + " " + message.arguments.expression.slice(7);
        message = { ...message, arguments: { ...message.arguments, expression } };
      }
    }
    message = { ...message, seq };
    const body = Buffer.from(JSON.stringify(message));
    const header = Buffer.from("Content-Length: " + body.length + "\r\n\r\n");
    const frame = Buffer.concat([header, body]);
    if (this.input) {
      this.input.write(frame);
    } else {
      this.pending.push(frame);
    }
  }

  dispose() {
    clearTimeout(this.startup);
    for (const request of this.consoleReplies.values()) {
      clearTimeout(request.timer);
    }
    this.socket?.destroy();
    this.child.kill();
    this.events.dispose();
  }
}

module.exports = { BravaDebugAdapter };
