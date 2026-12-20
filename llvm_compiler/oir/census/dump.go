package census

import (
	"fmt"
	"strings"
)

// Dump renders fn as indented text (debugging the spike).
func Dump(fn *Func) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "func %s\n", fn.Name)
	dumpBlock(&sb, fn.Body, 1)
	return sb.String()
}

func vs(v *Val) string {
	if v == nil {
		return "_"
	}
	m := map[Mode]string{Scalar: "s", Borrowed: "b", Owned: "o"}[v.Mode]
	n := fmt.Sprintf("%s%d", m, v.ID)
	if v.Loc != nil {
		n += "(" + v.Loc.Name + ")"
	}
	return n
}

func dumpBlock(sb *strings.Builder, b *Block, d int) {
	if b == nil {
		return
	}
	pad := strings.Repeat("  ", d)
	for _, n := range b.Nodes {
		switch x := n.(type) {
		case *Op:
			var as []string
			for _, a := range x.Args {
				as = append(as, vs(a))
			}
			fmt.Fprintf(sb, "%s%s = %s(%s) consumes=%d\n", pad, vs(x.Dst), x.Kind, strings.Join(as, ","), len(x.Consumes))
		case *Dup:
			fmt.Fprintf(sb, "%s%s = dup %s\n", pad, vs(x.Dst), vs(x.Src))
		case *Drop:
			if x.Loc != nil {
				fmt.Fprintf(sb, "%sdrop local %s\n", pad, x.Loc.Name)
			} else {
				fmt.Fprintf(sb, "%sdrop %s\n", pad, vs(x.V))
			}
		case *Bind:
			fmt.Fprintf(sb, "%sbind %s <- %s\n", pad, x.Loc.Name, vs(x.V))
		case *If:
			fmt.Fprintf(sb, "%sif %s\n", pad, vs(x.Cond))
			dumpBlock(sb, x.Then, d+1)
			fmt.Fprintf(sb, "%selse\n", pad)
			dumpBlock(sb, x.Else, d+1)
		case *Loop:
			fmt.Fprintf(sb, "%s%s src=%s\n", pad, x.Kind, vs(x.Src))
			dumpBlock(sb, x.Cond, d+1)
			dumpBlock(sb, x.Body, d+1)
		case *Return:
			fmt.Fprintf(sb, "%sreturn moved=%d drops=%d\n", pad, len(x.Moved), len(x.Drops))
		case *Exit:
			fmt.Fprintf(sb, "%sexit next=%v drops=%d\n", pad, x.Next, len(x.Drops))
		}
	}
}
