//go:build !windows

package main

import (
	"fmt"
	"os"
)

// The sampler reads threads through the Windows debugging API; on Linux,
// `perf record -g` over a frame-pointer build serves the same purpose.
func main() {
	fmt.Fprintln(os.Stderr, "brava-prof: Windows only; on Linux use perf record -g")
	os.Exit(2)
}
