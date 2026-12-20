// `with` bodies (docs/spec/design/language_server_m6_design.md section 7): the server sends
// the line ranges of each `with` body (custom request brava/withRegions) and
// the client shades them, so the scope of an owned resource is visible.
// A null answer (the file does not parse) keeps the shading as it is.
import * as vscode from "vscode";
import { LanguageClient } from "vscode-languageclient/node";

interface Region {
  startLine: number;
  endLine: number;
}

export function registerWithRegions(context: vscode.ExtensionContext, client: LanguageClient): void {
  const decoration = vscode.window.createTextEditorDecorationType({
    isWholeLine: true,
    backgroundColor: new vscode.ThemeColor("editor.rangeHighlightBackground"),
    borderWidth: "0 0 0 2px",
    borderStyle: "solid",
    borderColor: new vscode.ThemeColor("editorIndentGuide.activeBackground1"),
  });
  context.subscriptions.push(decoration);
  const timers = new Map<string, NodeJS.Timeout>();

  const refresh = async (editor: vscode.TextEditor, attempt = 0) => {
    if (editor.document.languageId !== "brava") {
      return;
    }
    try {
      const regions = await client.sendRequest<Region[] | null>("brava/withRegions", {
        textDocument: { uri: editor.document.uri.toString() },
      });
      if (!regions && attempt < 3) {
        // the check of the latest edit may not be done yet
        setTimeout(() => void refresh(editor, attempt + 1), 1200);
      }
      if (regions) {
        editor.setDecorations(
          decoration,
          regions.map((r) => new vscode.Range(r.startLine, 0, r.endLine, 0))
        );
      }
    } catch {
      // the server is restarting; the next change asks again
    }
  };

  const later = (editor: vscode.TextEditor, ms: number) => {
    const key = editor.document.uri.toString();
    clearTimeout(timers.get(key));
    timers.set(key, setTimeout(() => void refresh(editor), ms));
  };

  context.subscriptions.push(
    vscode.window.onDidChangeActiveTextEditor((e) => e && later(e, 300)),
    vscode.workspace.onDidChangeTextDocument((e) => {
      for (const editor of vscode.window.visibleTextEditors) {
        if (editor.document === e.document) {
          later(editor, 700); // after the server's own re-check
        }
      }
    })
  );
  vscode.window.visibleTextEditors.forEach((e) => later(e, 500));
}
