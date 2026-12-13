#!/usr/bin/env python3
"""Count `sorry`/`admit` tokens in Lean source at a git revision, ignoring comments, docstrings and strings.

Usage: count-sorries.py <repo> <rev>   prints "<total>" and, on stderr, "path:count" per file.
Used by CI and the local merge checks: Lake does not replay `declaration uses sorry` warnings for modules restored from the
artifact cache, so build logs cannot be used to count sorries.
"""
import re, subprocess, sys

def strip(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth:
            if src.startswith("-/", i): depth -= 1; i += 2
            else: i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        c = src[i]
        if c == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1; continue
        out.append(c); i += 1
    return "".join(out)

repo, rev = sys.argv[1], sys.argv[2]
files = subprocess.run(["git", "-C", repo, "ls-tree", "-r", "--name-only", rev, "--", "ExoticS4"],
                       capture_output=True, text=True, check=True).stdout.split()
total = 0
for f in files:
    if not f.endswith(".lean"): continue
    src = subprocess.run(["git", "-C", repo, "show", f"{rev}:{f}"], capture_output=True, text=True, check=True).stdout
    k = len(re.findall(r"(?<![\w.'])sorry(?![\w'])", strip(src)))
    if k: print(f"{f}:{k}", file=sys.stderr); total += k
print(total)
