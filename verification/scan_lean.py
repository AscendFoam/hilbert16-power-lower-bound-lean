"""Scan project Lean source with the project lexer; report executable tokens."""
from __future__ import annotations
import re
import unicodedata
from pathlib import Path
import json

COMMENT_KINDS = ("line", "block", "doc", "moddoc")

class LexError(Exception):
    pass

def _ident_cont(c: str) -> bool:
    return c in "_'!?" or unicodedata.category(c)[0] in "LN"

_CHAR = re.compile(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[\\\"'ntr0])|[^\\'\n])'")

def lex(s: str) -> list[tuple[str, int, int]]:
    """Split source into segments (kind, start, end); kinds: code, ws, string, char, line, block, doc, moddoc."""
    segs, i, n, start = [], 0, len(s), None

    def flush(upto):
        nonlocal start
        if start is not None and start < upto:
            segs.append(("code", start, upto))
        start = None

    while i < n:
        c = s[i]
        if c in " \t\r\n":
            flush(i); j = i
            while j < n and s[j] in " \t\r\n":
                j += 1
            segs.append(("ws", i, j)); i = j; continue
        if s.startswith("--", i):
            flush(i); j = s.find("\n", i); j = n if j == -1 else j
            segs.append(("line", i, j)); i = j; continue
        if s.startswith("/-", i):
            flush(i)
            kind = "doc" if s.startswith("/--", i) else "moddoc" if s.startswith("/-!", i) else "block"
            depth, j = 1, i + (2 if kind == "block" else 3)
            while depth:
                if j >= n:
                    raise LexError(f"unterminated comment at {i}")
                if s.startswith("/-", j):
                    depth += 1; j += 2
                elif s.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            segs.append((kind, i, j)); i = j; continue
        if c == '"':
            flush(i); j = i + 1
            while True:
                if j >= n:
                    raise LexError(f"unterminated string at {i}")
                if s[j] == "\\":
                    j += 2
                elif s[j] == '"':
                    j += 1; break
                else:
                    j += 1
            segs.append(("string", i, j)); i = j; continue
        if c == "'" and not (i > 0 and _ident_cont(s[i - 1])):
            m = _CHAR.match(s, i)
            if m:
                flush(i); segs.append(("char", i, m.end())); i = m.end(); continue
        if c == "«":
            flush(i); j = s.find("»", i)
            if j == -1:
                raise LexError(f"unterminated « at {i}")
            segs.append(("code", i, j + 1)); i = j + 1; continue
        if start is None:
            start = i
        i += 1
    flush(n)
    return segs

def strip(s: str) -> str:
    """The source with every comment replaced by a space."""
    return "".join(" " if k in COMMENT_KINDS else s[a:b] for k, a, b in lex(s))

def sorry_count(s: str) -> int:
    code = strip(s)
    code = "".join(" " if k in ("string", "char") else code[a:b] for k, a, b in lex(code))
    return len(re.findall(r"(?<![\w.'])(?:sorry|admit)(?![\w'])", code))

SENSITIVE = re.compile(r"(?<![\w'])(?:sorry|admit|sorryAx|native_decide|ofReduceBool|axiom)(?![\w'])")
def inspect_files(paths):
    findings = {}
    checked = 0
    for path in paths:
        checked += 1
        data = path.read_bytes()
        if not any(e in data for e in (b'sorry', b'admit', b'native_decide', b'ofReduceBool', b'axiom')):
            continue
        source = data.decode()
        filtered = "".join(source[a:b] if k == "code" else " " for k, a, b in lex(source))
        tokens = sorted(set(SENSITIVE.findall(filtered)))
        if tokens:
            findings[str(path)] = tokens
    return {"files_checked": checked, "sensitive_tokens_in_code": findings}
if __name__ == "__main__":
    project=Path(__file__).resolve().parents[1]/"lean"
    print(json.dumps(inspect_files(p for p in project.rglob("*.lean") if not any(n.startswith(".") for n in p.relative_to(project).parts)), indent=2))
