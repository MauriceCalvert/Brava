# The functions a kernel generator emits beside its kernel (BL-8,
# docs/engineering_laws.md): each stage of a kernel is a function of the
# generated package, defined once and called from the kernel (or from another
# stage), so no function is longer than the cap and no carry equation of the
# Bits calls reaches the proof of the kernel (finding #2960).
#
# A stage is built by a Python function that emits its body into a fresh
# generator `h` (so its local names start again at 1) and returns the
# expressions it returns. It promises nothing (`ensure none`); what a caller
# needs to know of a result is in the result's type or restated by the caller.
# `require` states only what the body needs of its arguments (a stage proves
# nothing about its caller).
from wordgen64 import G2


def words(prefix, k):
    return ['%s%d' % (prefix, i + 1) for i in range(k)]


def wparams(prefix, k, ty='Word64'):
    return [(n, ty) for n in words(prefix, k)]


class Fns:
    def __init__(s, gcls=G2):
        s.gcls = gcls
        s.items = {}          # name -> (lines, cost counter, result types)

    def define(s, name, params, rets, build, comment, require=None):
        """Define the function `name` once; `build(h, *parameter names)`
        emits the body into h (indent 2) and returns the result expressions,
        or None when it wrote its own `return` lines."""
        if name in s.items:
            return name
        h = s.gcls()
        h.ind = 2
        h.cost_begin()
        outs = build(h, *[p for p, _ in params])
        _, _, cost = h.cost_end()
        head = '    function %s(%s) return %s' % (
            name, ', '.join('%s: %s' % p for p in params), ', '.join(rets))
        lines = ['    # ' + c for c in comment.split('\n')]
        lines += [head, '        require %s' % (require or 'none'), '        ensure  none', '    is']
        lines += h.lines
        if outs is not None:
            lines.append('        return %s' % ', '.join(outs))
        lines += ['    end %s' % name, '']
        s.items[name] = (lines, cost, list(rets))
        return name

    def call(s, g, name, args, lhs=None, prefix='st'):
        """Emit `lhs = name(args)`; lhs entries are `x: Type` declarations,
        existing names or '_'; by default one fresh declared name per result.
        Returns the bare names."""
        _, cost, rets = s.items[name]
        if lhs is None:
            lhs = ['%s: %s' % (g.fresh(prefix), t) for t in rets]
        assert len(lhs) == len(rets), (name, lhs, rets)
        if getattr(g, 'cstack', None):
            c, m = g.cstack[-1]
            for key, v in cost.items():
                c[key] = c.get(key, 0) + v * m
        g.e('%s = %s(%s)' % (', '.join(lhs), name, ', '.join(str(a) for a in args)))
        return [x.split(':')[0].strip() for x in lhs]

    def cost(s, name):
        return s.items[name][1]

    def emit(s, out):
        for name in s.items:
            out.extend(s.items[name][0])
