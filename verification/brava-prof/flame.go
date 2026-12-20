package main

import (
	"fmt"
	"hash/fnv"
	"html"
	"io"
	"strings"
)

const (
	flameWidth = 1200.0
	flameRow   = 17.0
	flameTop   = 34.0
	flameChar  = 6.6 // average glyph width at 11 px
)

// writeFlame draws the call tree as an icicle graph (callers above callees,
// width proportional to samples) in a self-contained SVG: hover shows the
// counts, a click zooms into a frame, a click on the top bar zooms out.
func writeFlame(w io.Writer, title string, root *node) {
	depth := treeDepth(root)
	height := flameTop + float64(depth+1)*flameRow + 8
	fmt.Fprintf(w, `<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="%.0f" height="%.0f" viewBox="0 0 %.0f %.0f" font-family="Consolas, monospace" font-size="11">
<style>g.f rect{stroke:#fff;stroke-width:0.5;rx:2} g.f:hover rect{stroke:#000;stroke-width:1} g.f{cursor:pointer} text{pointer-events:none}</style>
<rect width="100%%" height="100%%" fill="#fbfbf8"/>
<text x="8" y="20" font-size="14">%s</text>
<text id="hint" x="%.0f" y="20" text-anchor="end" fill="#666">click a frame to zoom, the top bar to reset</text>
`, flameWidth, height, flameWidth, height, html.EscapeString(title), flameWidth-8)
	var emit func(n *node, x0 float64, d int)
	emit = func(n *node, x0 float64, d int) {
		frac := float64(n.total) / float64(root.total)
		x, wd, y := x0*flameWidth, frac*flameWidth, flameTop+float64(d)*flameRow
		if wd >= 0.3 {
			label := fmt.Sprintf("%s — %d samples, %.2f %%", n.name, n.total, 100*frac)
			if n.self > 0 {
				label += fmt.Sprintf(", self %.2f %%", 100*float64(n.self)/float64(root.total))
			}
			fmt.Fprintf(w, `<g class="f" data-x="%.6f" data-w="%.6f" data-d="%d"><title>%s</title><rect x="%.2f" y="%.1f" width="%.2f" height="%.1f" fill="%s"/><text x="%.2f" y="%.1f">%s</text></g>
`, x0, frac, d, html.EscapeString(label), x, y, wd, flameRow-1, colour(n.name, d), x+3, y+12, html.EscapeString(fit(n.name, wd)))
		}
		cx := x0
		for _, c := range n.sorted() {
			emit(c, cx, d+1)
			cx += float64(c.total) / float64(root.total)
		}
	}
	emit(root, 0, 0)
	fmt.Fprintf(w, `<script><![CDATA[
const W=%.0f, CH=%.1f;
const gs=[...document.querySelectorAll('g.f')];
function fit(name,w){const n=Math.floor((w-6)/CH);return n<3?'':(name.length<=n?name:name.slice(0,n-1)+'…');}
function zoom(x0,w,d){
  for(const g of gs){
    const gx=+g.dataset.x, gw=+g.dataset.w, gd=+g.dataset.d;
    const r=g.querySelector('rect'), t=g.querySelector('text');
    const name=g.querySelector('title').textContent.split(' — ')[0];
    let nx, nw;
    if(gd<d){ if(gx<=x0+1e-12 && gx+gw>=x0+w-1e-12){nx=0;nw=W;} }
    else if(gx>=x0-1e-12 && gx+gw<=x0+w+1e-12){nx=(gx-x0)/w*W; nw=gw/w*W;}
    if(nw===undefined||nw<0.3){g.style.display='none';continue;}
    g.style.display=''; r.setAttribute('x',nx); r.setAttribute('width',nw);
    t.setAttribute('x',nx+3); t.textContent=fit(name,nw);
  }
}
for(const g of gs) g.addEventListener('click',()=>zoom(+g.dataset.x,+g.dataset.w,+g.dataset.d));
]]></script>
</svg>
`, flameWidth, flameChar)
}

func treeDepth(n *node) int {
	d := 0
	for _, c := range n.children {
		if cd := treeDepth(c) + 1; cd > d {
			d = cd
		}
	}
	return d
}

// fit shortens name to the box width.
func fit(name string, width float64) string {
	n := int((width - 6) / flameChar)
	if n < 3 {
		return ""
	}
	return clip(name, n)
}

// colour gives each package its own hue, warm for program and Core code,
// cool for the runtime, grey for system DLLs, so a package's frames read as
// one region.
func colour(name string, depth int) string {
	if depth == 0 {
		return "#d9d9d9"
	}
	pkg := name
	if i := strings.IndexAny(name, ".!"); i > 0 {
		pkg = name[:i]
	}
	h := fnv.New32a()
	h.Write([]byte(pkg))
	v := h.Sum32()
	light := 62 + int(v>>8%12)
	switch {
	case strings.Contains(name, ".dll!") || strings.HasPrefix(name, "extern "):
		return fmt.Sprintf("hsl(0,0%%,%d%%)", 70+int(v%10))
	case strings.HasPrefix(pkg, "Runtime"):
		return fmt.Sprintf("hsl(%d,55%%,%d%%)", 190+int(v%40), light)
	}
	return fmt.Sprintf("hsl(%d,75%%,%d%%)", int(v%55), light)
}
