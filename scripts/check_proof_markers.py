#!/usr/bin/env python3
"""Reject unfinished proof markers in Lean source.

Fails if the word ``sorry``, ``admit`` or ``axiom`` occurs as a token in Lean
code. Comments (including nested block comments and doc comments) and string
literals are ignored, so prose may use these words. Unlike a line-anchored text
search, this also finds markers in the middle of a line, such as ``by sorry``,
and declarations with modifiers, such as ``private axiom``.

``#print axioms`` is not affected, because ``axioms`` is a different token.

Usage: check_proof_markers.py PATH [PATH ...]
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

MARKER = re.compile(r"(?<![\w.'!?«])(sorry|admit|axiom)(?![\w'!?»])")


def strip_comments_and_strings(text: str) -> str:
    """Blank out comments and strings, keeping every line number unchanged."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth and two == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text[i] == "'" and re.match(r"'(\\.|[^\\'\n])'", text[i:i + 4]) and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")
        ):
            width = 4 if text[i + 1] == "\\" else 3
            out.append(" " * width)
            i += width
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                step = 2 if text[i] == "\\" else 1
                out.append("".join("\n" if c == "\n" else " " for c in text[i:i + step]))
                i += step
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def find_markers(text: str) -> list[tuple[int, str]]:
    code = strip_comments_and_strings(text)
    return [
        (number, match.group(1))
        for number, line in enumerate(code.splitlines(), start=1)
        for match in MARKER.finditer(line)
    ]


def main(arguments: list[str]) -> int:
    if not arguments:
        print("usage: check_proof_markers.py PATH [PATH ...]", file=sys.stderr)
        return 2
    files: list[Path] = []
    for argument in arguments:
        path = Path(argument)
        if path.is_dir():
            files.extend(sorted(path.rglob("*.lean")))
        elif path.is_file():
            files.append(path)
        else:
            print(f"FAIL: no such file or directory: {path}", file=sys.stderr)
            return 2
    if not files:
        print("FAIL: no Lean files found", file=sys.stderr)
        return 2
    found = False
    for path in files:
        for number, marker in find_markers(path.read_text(encoding="utf-8")):
            print(f"{path}:{number}: unfinished proof marker: {marker}")
            found = True
    if not found:
        print(f"PASS: no unfinished proof markers in {len(files)} Lean files")
    return int(found)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
