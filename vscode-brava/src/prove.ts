// Proof status (docs/spec/design/language_server_m6_design.md section 5): an explicit
// "Prove" action runs the batch compiler, whose proof layer is on by
// default, as a separate process on the saved file, and shows each
// undischarged obligation as a diagnostic. A new run, an edit, or closing
// the file cancels the running proof. The language server is not involved:
// editing never waits on a proof.
import * as vscode from "vscode";
import { ChildProcess, spawn } from "child_process";

const COMMAND = "brava.proveUnit";
// file:line:col: error E_UNPROVEN: in fn: message   (E_FLOAT_CEILING alike)
// brava-prove: file:line:col: proven|unproven function   (--prove-report)
const VERDICT = /^brava-prove: (.*?):(\d+):(\d+): (proven|unproven) (.*)$/;
const LINE = /^(.*?):(\d+):(\d+): (error|warning) (E_[A-Z_]+): (.*)$/;

interface Verdict {
  line: number;
  name: string;
  proven: boolean;
}

interface Run {
  child: ChildProcess;
  uri: vscode.Uri;
}

export function registerProve(
  context: vscode.ExtensionContext,
  setting: (name: string) => string
): void {
  const diagnostics = vscode.languages.createDiagnosticCollection("brava-prove");
  const status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 0);
  const output = vscode.window.createOutputChannel("Brava Prove");
  const running = new Map<string, Run>();
  const verdicts = new Map<string, Verdict[]>();
  const lensChanged = new vscode.EventEmitter<void>();
  context.subscriptions.push(lensChanged);
  context.subscriptions.push(diagnostics, status, output);

  const cancel = (uri: vscode.Uri) => {
    const run = running.get(uri.toString());
    if (run) {
      running.delete(uri.toString());
      run.child.kill();
    }
  };

  const prove = async (arg?: vscode.Uri) => {
    const editor = vscode.window.activeTextEditor;
    const uri = arg ?? editor?.document.uri;
    if (!uri || !uri.fsPath.endsWith(".brava")) {
      vscode.window.showInformationMessage("Open a Brava file to prove it.");
      return;
    }
    const doc = await vscode.workspace.openTextDocument(uri);
    if (doc.isDirty) {
      if (!(await doc.save())) {
        vscode.window.showWarningMessage("Save the Brava file before proving it.");
        return;
      }
    }
    cancel(uri);
    diagnostics.delete(uri);
    status.text = "$(sync~spin) Brava: proving " + vscode.workspace.asRelativePath(uri);
    status.show();
    const started = Date.now();
    const child = spawn(
      setting("bravacPath"),
      ["--check-only", "--prove-report", "--stdlib", setting("stdlibPath"), uri.fsPath],
      { windowsHide: true }
    );
    running.set(uri.toString(), { child, uri });
    let stdout = "";
    let stderr = "";
    let spawnError: Error | undefined;
    child.stdout.setEncoding("utf8").on("data", (d) => (stdout += d));
    child.stderr.setEncoding("utf8").on("data", (d) => (stderr += d));
    child.on("error", (error) => { spawnError = error; });
    child.on("close", (code) => {
      if (running.get(uri.toString())?.child !== child) {
        return; // cancelled or replaced
      }
      running.delete(uri.toString());
      const text = [stdout, stderr, spawnError?.message ?? ""].join("\n");
      const byFile = new Map<string, vscode.Diagnostic[]>();
      let proofErrors = 0;
      let otherErrors = 0;
      const mine: Verdict[] = [];
      for (const raw of text.split(/\r?\n/)) {
        const v = VERDICT.exec(raw);
        if (v) {
          const same =
            !/^([A-Za-z]:|[\\/])/.test(v[1]) ||
            vscode.Uri.file(v[1]).toString() === uri.toString();
          if (same) {
            mine.push({ line: Math.max(0, parseInt(v[2], 10) - 1), name: v[5], proven: v[4] === "proven" });
          }
          continue;
        }
        const m = LINE.exec(raw);
        if (!m) {
          continue;
        }
        const line = Math.max(0, parseInt(m[2], 10) - 1);
        const col = Math.max(0, parseInt(m[3], 10) - 1);
        const code = m[5];
        if (code !== "E_UNPROVEN" && code !== "E_FLOAT_CEILING") {
          otherErrors++;
          continue; // ordinary diagnostics are the language server's
        }
        proofErrors++;
        const d = new vscode.Diagnostic(
          new vscode.Range(line, col, line, col + 1),
          m[6],
          m[4] === "warning" ? vscode.DiagnosticSeverity.Warning : vscode.DiagnosticSeverity.Error
        );
        d.code = code;
        d.source = "brava-prove";
        const key = vscode.Uri.file(m[1]).toString();
        byFile.set(key, [...(byFile.get(key) ?? []), d]);
      }
      for (const [key, ds] of byFile) {
        diagnostics.set(vscode.Uri.parse(key), ds);
      }
      verdicts.set(uri.toString(), mine);
      lensChanged.fire();
      const secs = ((Date.now() - started) / 1000).toFixed(1);
      output.appendLine(`[${new Date().toLocaleTimeString()}] ${uri.fsPath}: ${secs}s\n${text}`);
      if (otherErrors > 0) {
        status.text = `$(warning) Brava: not proven, ${otherErrors} other error(s) (${secs}s)`;
      } else if (proofErrors > 0) {
        const ok = mine.filter((x) => x.proven).length;
        status.text = mine.length > 0
          ? `$(error) Brava: ${ok} of ${mine.length} functions proven, ${mine.length - ok} unproven (${secs}s)`
          : `$(error) Brava: ${proofErrors} unproven (${secs}s)`;
      } else if (spawnError || code !== 0 || mine.length === 0) {
        status.text = "$(warning) Brava: no proof verdict (see Brava Prove output)";
      } else {
        status.text = `$(check) Brava: ${mine.length} of ${mine.length} functions proven (${secs}s)`;
      }
      setTimeout(() => status.hide(), 15000);
    });
  };

  context.subscriptions.push(
    vscode.commands.registerCommand(COMMAND, prove),
    vscode.languages.registerCodeLensProvider(
      { scheme: "file", language: "brava" },
      {
        onDidChangeCodeLenses: lensChanged.event,
        provideCodeLenses(document) {
          const top = new vscode.Range(0, 0, 0, 0);
          const lenses = [
            new vscode.CodeLens(top, { title: "$(shield) Prove", command: COMMAND, arguments: [document.uri] }),
          ];
          for (const v of verdicts.get(document.uri.toString()) ?? []) {
            if (v.line < document.lineCount) {
              lenses.push(
                new vscode.CodeLens(new vscode.Range(v.line, 0, v.line, 0), {
                  title: v.proven ? "$(check) proven" : "$(error) unproven",
                  command: "",
                })
              );
            }
          }
          return lenses;
        },
      }
    ),
    vscode.workspace.onDidChangeTextDocument((e) => {
      // an edit makes the shown result stale and a running proof moot
      cancel(e.document.uri);
      diagnostics.delete(e.document.uri);
      if (verdicts.delete(e.document.uri.toString())) {
        lensChanged.fire();
      }
    }),
    vscode.workspace.onDidCloseTextDocument((d) => {
      cancel(d.uri);
      diagnostics.delete(d.uri);
    })
  );
}
