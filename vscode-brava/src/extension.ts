import * as vscode from "vscode";
import { registerProve } from "./prove";
import { registerWithRegions } from "./withRegions";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
  TransportKind,
} from "vscode-languageclient/node";

// eslint-disable-next-line @typescript-eslint/no-var-requires
const { activate: activateDebugger } = require("../debugger") as {
  activate(context: vscode.ExtensionContext): void;
};

let client: LanguageClient | undefined;

function setting(name: string): string {
  return vscode.workspace.getConfiguration("brava").get<string>(name, "");
}

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  // Source debugging through LLDB (debugger.js, shared with the plain-JS
  // debugger the extension had before the language server).
  activateDebugger(context);
  const serverOptions: ServerOptions = {
    command: setting("serverPath"),
    args: ["--bravac", setting("bravacPath"), "--stdlib", setting("stdlibPath")],
    transport: TransportKind.stdio,
  };
  const clientOptions: LanguageClientOptions = {
    documentSelector: [{ scheme: "file", language: "brava" }],
    outputChannelName: "Brava Language Server",
  };
  client = new LanguageClient("brava", "Brava Language Server", serverOptions, clientOptions);
  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration(async (e) => {
      if (e.affectsConfiguration("brava")) {
        const choice = await vscode.window.showInformationMessage(
          "Brava settings changed: restart the language server to apply them.",
          "Restart"
        );
        if (choice === "Restart" && client) {
          await client.stop();
          await client.start();
        }
      }
    })
  );
  registerProve(context, setting);
  await client.start();
  registerWithRegions(context, client);
}

export async function deactivate(): Promise<void> {
  if (client) {
    await client.stop();
  }
}
