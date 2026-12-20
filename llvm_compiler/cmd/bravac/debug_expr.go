package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

func emitDebugExpression(unit *compiledFile, f flags, out io.Writer) error {
	var source *parse.File
	if f.debugFile == "" && len(unit.pkg.Files) == 1 {
		source = unit.pkg.Files[0]
	} else {
		path, err := filepath.Abs(f.debugFile)
		if err != nil {
			return err
		}
		for _, file := range unit.pkg.Files {
			if file.Name == path {
				source = file
				break
			}
		}
	}
	if source == nil || f.debugLine < 1 || f.debugColumn < 1 {
		return fmt.Errorf("E_DEBUG_EXPRESSION: supply a source file, line and column in the stopped unit")
	}
	data, err := os.ReadFile(source.Name)
	if err != nil {
		return err
	}
	offset, valid := debugSourceOffset(data, f.debugLine, f.debugColumn)
	if !valid {
		return fmt.Errorf("E_DEBUG_EXPRESSION: stop location is outside %s", source.Name)
	}
	if f.debugAssignment != "" {
		input := []byte(f.debugAssignment)
		stmt, diagnostics := parse.ParseAssignment(input, "<debug input>")
		if diag.HasErrors(diagnostics) {
			return fmt.Errorf("%s", diag.Report(diagnostics, input))
		}
		plan, err := check.CheckDebugAssignment(source, offset, stmt, unit.cr)
		if err != nil {
			return err
		}
		return json.NewEncoder(out).Encode(plan)
	}
	input := []byte(f.debugExpression)
	expr, diagnostics := parse.ParseExpression(input, "<debug expression>")
	if diag.HasErrors(diagnostics) {
		return fmt.Errorf("%s", diag.Report(diagnostics, input))
	}
	if f.debugValues != "" {
		var data []byte
		if f.debugValues == "-" {
			data, err = io.ReadAll(os.Stdin)
		} else {
			data, err = os.ReadFile(f.debugValues)
		}
		if err != nil {
			return err
		}
		var values map[string]json.RawMessage
		if err := json.Unmarshal(data, &values); err != nil {
			return fmt.Errorf("E_DEBUG_EXPRESSION: the frame values are not a JSON object: %v", err)
		}
		result, err := check.EvaluateDebugExpression(source, offset, expr, values, unit.cr)
		if err != nil {
			return err
		}
		return json.NewEncoder(out).Encode(result)
	}
	plan, err := check.CheckDebugExpression(source, offset, expr, unit.cr)
	if err != nil {
		return err
	}
	if plan.Op == "cte" {
		// The debugger evaluates the same text over the frame's values.
		plan.Value = f.debugExpression
	}
	return json.NewEncoder(out).Encode(plan)
}

func debugSourceOffset(data []byte, line, column int) (int, bool) {
	start := 0
	for range line - 1 {
		next := bytes.IndexByte(data[start:], '\n')
		if next < 0 {
			return 0, false
		}
		start += next + 1
	}
	end := bytes.IndexByte(data[start:], '\n')
	if end < 0 {
		end = len(data) - start
	}
	return start + column - 1, column-1 <= end
}
