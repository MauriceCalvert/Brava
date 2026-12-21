"""Sphinx domain for the Brava programming language.

Defines five object types — func, type, package, contract, const — each
with a directive (to declare a symbol) and a cross-reference role (to
link to one). Declarations behave like any other Sphinx ObjectDescription:
they emit an HTML target and an index entry, and they populate the
project's `objects.inv` so other Sphinx sites can intersphinx-link to
Brava symbols by name.

Usage in MyST Markdown:

    :::{brava:func} map_keys(m: Map(K, V)) → List(K)
    Returns the keys of the map in iteration order.
    :::

    See {brava:func}`map_keys` for the keys of a map.

Once `nitpicky = True`, a typo in the role target breaks the build,
giving Brava symbols the same rename-safety as section labels.
"""

from __future__ import annotations

from typing import Any, Iterable, Iterator

from docutils import nodes
from docutils.parsers.rst import directives
from pygments.token import STANDARD_TYPES, Token

from sphinx.addnodes import desc_signature
from sphinx.application import Sphinx
from sphinx.builders import Builder
from sphinx.directives import ObjectDescription
from sphinx.domains import Domain, ObjType
from sphinx.environment import BuildEnvironment
from sphinx.roles import XRefRole
from sphinx.util import logging
from sphinx.util.nodes import make_refnode

_log = logging.getLogger(__name__)


def _brava_lexer():
    """Resolve the Brava Pygments lexer lazily (avoids import order
    issues when the domain extension loads before conf.py finishes
    setting up the Pygments path)."""
    try:
        from sphinx.highlighting import lexers
        return lexers.get("brava")
    except Exception:
        return None


def _highlight_signature(text: str) -> list[nodes.Node]:
    """Tokenise `text` with the Brava lexer and return inline nodes
    whose CSS classes match the Pygments stylesheet (`.nb`, `.nf`,
    `.k`, etc.). The whole sequence is wrapped in a `highlight` span
    so the theme's existing light/dark Pygments rules apply without
    needing extra CSS."""
    lexer = _brava_lexer()
    if lexer is None:
        return [nodes.Text(text)]
    out: list[nodes.Node] = []
    for tok_type, value in lexer.get_tokens(text):
        if value == "":
            continue
        if tok_type in (Token.Text, Token.Whitespace) or value.isspace():
            out.append(nodes.Text(value))
            continue
        css = _pygments_class(tok_type)
        if css:
            out.append(nodes.inline(value, value, classes=[css]))
        else:
            out.append(nodes.Text(value))
    return [nodes.inline("", "", *out, classes=["highlight"])]


def _pygments_class(tok_type) -> str:
    """Walk up the token-type hierarchy until STANDARD_TYPES has a
    short class name (e.g. 'nb' for Name.Builtin)."""
    t = tok_type
    while t and t not in STANDARD_TYPES:
        t = t.parent
    return STANDARD_TYPES.get(t, "") if t else ""


class BravaObject(ObjectDescription[str]):
    """Base for every Brava declaration directive.

    Subclasses set ``obj_type`` (the role/directive name, e.g. ``func``)
    and ``obj_label`` (the human-readable prefix shown in the rendered
    signature, e.g. ``function``).
    """

    obj_type: str = ""
    obj_label: str = ""

    has_content = True
    required_arguments = 1
    optional_arguments = 0
    final_argument_whitespace = True
    option_spec = {
        "noindex": directives.flag,
    }

    def handle_signature(self, sig: str, signode: desc_signature) -> str:
        # The argument is a free-form signature like "map_keys(m: Map(K, V))"
        # or just a name like "String". The leading identifier becomes
        # the symbol name; the remainder (parameter list, return type)
        # passes through the Brava Pygments lexer so types and keywords
        # pick up the same colours as fenced code blocks.
        name = _leading_name(sig)
        signode["fullname"] = name
        signode += nodes.emphasis(self.obj_label + " ", self.obj_label + " ")
        signode += nodes.strong(name, name)
        rest = sig[len(name):]
        if rest:
            for n in _highlight_signature(rest):
                signode += n
        return name

    def add_target_and_index(self, name: str, sig: str, signode: desc_signature) -> None:
        # HTML id must be unique within a document. Domain registration
        # is independent — duplicates there are caught and warned about
        # in BravaDomain.add_object.
        targetid = f"brava-{self.obj_type}-{name}"
        if targetid in self.state.document.ids:
            n = 2
            while f"{targetid}-{n}" in self.state.document.ids:
                n += 1
            targetid = f"{targetid}-{n}"
        signode["ids"].append(targetid)
        self.state.document.note_explicit_target(signode)
        domain = self.env.get_domain("brava")
        assert isinstance(domain, BravaDomain)
        domain.add_object(self.obj_type, name, self.env.docname, targetid, location=signode)
        if "noindex" not in self.options:
            self.indexnode["entries"].append(
                ("single", f"{self.obj_label}; {name}", targetid, "", None)
            )


class BravaFunction(BravaObject):
    obj_type = "func"
    obj_label = "function"


class BravaType(BravaObject):
    obj_type = "type"
    obj_label = "type"


class BravaPackage(BravaObject):
    obj_type = "package"
    obj_label = "package"


class BravaContract(BravaObject):
    obj_type = "contract"
    obj_label = "contract"


class BravaConstant(BravaObject):
    obj_type = "const"
    obj_label = "constant"


def _leading_name(sig: str) -> str:
    """Return the identifier at the start of ``sig``, stripping at the
    first non-name character ('(', ' ', ':', '<', '|', etc.)."""
    end = 0
    for ch in sig:
        if ch.isalnum() or ch == "_" or ch == ".":
            end += 1
        else:
            break
    return sig[:end] if end else sig.strip()


class BravaDomain(Domain):
    name = "brava"
    label = "Brava"

    object_types = {
        "func":     ObjType("function", "func"),
        "type":     ObjType("type", "type"),
        "package":  ObjType("package", "package"),
        "contract": ObjType("contract", "contract"),
        "const":    ObjType("constant", "const"),
    }

    directives = {
        "func":     BravaFunction,
        "type":     BravaType,
        "package":  BravaPackage,
        "contract": BravaContract,
        "const":    BravaConstant,
    }

    roles = {
        "func":     XRefRole(),
        "type":     XRefRole(),
        "package":  XRefRole(),
        "contract": XRefRole(),
        "const":    XRefRole(),
    }

    # `data` shape: { "objects": { (obj_type, name): (docname, targetid) } }
    initial_data: dict[str, Any] = {"objects": {}}

    def add_object(
        self,
        obj_type: str,
        name: str,
        docname: str,
        targetid: str,
        location: Any | None = None,
    ) -> None:
        key = (obj_type, name)
        if key in self.data["objects"]:
            other_doc, _ = self.data["objects"][key]
            _log.warning(
                "duplicate brava:%s declaration for %r (also declared in %s)",
                obj_type,
                name,
                other_doc,
                location=location,
                type="brava",
                subtype="duplicate",
            )
            return
        self.data["objects"][key] = (docname, targetid)

    def clear_doc(self, docname: str) -> None:
        for key, (dn, _) in list(self.data["objects"].items()):
            if dn == docname:
                del self.data["objects"][key]

    def merge_domaindata(self, docnames: Iterable[str], otherdata: dict[str, Any]) -> None:
        for key, val in otherdata["objects"].items():
            if val[0] in docnames:
                self.data["objects"][key] = val

    def resolve_xref(
        self,
        env: BuildEnvironment,
        fromdocname: str,
        builder: Builder,
        typ: str,
        target: str,
        node: nodes.Element,
        contnode: nodes.Element,
    ) -> nodes.Element | None:
        objects = self.data["objects"]
        # Exact (typ, target) lookup first.
        hit = objects.get((typ, target))
        if hit is None:
            return None
        docname, targetid = hit
        return make_refnode(builder, fromdocname, docname, targetid, contnode, target)

    def get_objects(self) -> Iterator[tuple[str, str, str, str, str, int]]:
        for (obj_type, name), (docname, targetid) in self.data["objects"].items():
            yield (name, name, obj_type, docname, targetid, 1)


def setup(app: Sphinx) -> dict[str, Any]:
    app.add_domain(BravaDomain)
    return {
        "version": "0.1",
        "parallel_read_safe": True,
        "parallel_write_safe": True,
    }
