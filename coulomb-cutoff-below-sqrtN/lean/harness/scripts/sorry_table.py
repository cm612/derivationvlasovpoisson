#!/usr/bin/env python3
"""List theorem/lemma declarations in CoulombCutoff/**/*.lean and whether they contain sorry.

Usage:
  python3 harness/scripts/sorry_table.py            # print table rows and the Counts line
  python3 harness/scripts/sorry_table.py --write harness/STATUS.md
      # replace the table rows and the Counts line in STATUS.md (other content untouched)

Node id: first docstring citation matching A.<tag>.<n>[a-z] or B.<tag>.<n>[a-z].
Risk: column 7 of the matching row of harness/PLAN.md (section 7.1 rows have 8 cells).
Standard library only.
"""
import re
import sys
from pathlib import Path

LEAN_ROOT = Path(__file__).resolve().parents[2]
SRC = LEAN_ROOT / "CoulombCutoff"
PLAN = LEAN_ROOT / "harness" / "PLAN.md"
STATUS = LEAN_ROOT / "harness" / "STATUS.md"

NODE_RE = re.compile(r"(?<![A-Za-z0-9_.])([AB]\.[A-Za-z0-9]+\.[0-9]+[a-z]?)")
DECL_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable|nonrec|scoped|local)\s+)*"
    r"(theorem|lemma)\s+([^\s:({\[]+)"
)
SORRY_RE = re.compile(r"\bsorry\b")
HEADER = "| Node | Label | Lean name | File | Risk | State | Level | Attempts | Deviations | Note |"


def scan_comments(text):
    """Blank out comments (keeping newlines and lengths); return code text and per-line block flags."""
    out = []
    block_at_line_start = [False]
    i, n = 0, len(text)
    depth = 0
    in_line = in_str = False
    while i < n:
        c = text[i]
        if c == "\n":
            out.append("\n")
            in_line = False
            block_at_line_start.append(depth > 0)
            i += 1
            continue
        if in_line:
            out.append(" ")
            i += 1
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            if c == "\\":
                out.append("  ")
                i += 2
                continue
            if c == '"':
                in_str = False
            out.append(c)
            i += 1
            continue
        if c == '"':
            in_str = True
            out.append(c)
        elif text.startswith("--", i):
            in_line = True
            out.append("  ")
            i += 2
            continue
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            continue
        else:
            out.append(c)
        i += 1
    return "".join(out), block_at_line_start


def chunks_of(orig_lines, code_lines, block_flags):
    """Split a file into top-level chunks: each starts at a non-indented line outside a block comment."""
    starts = []
    for idx, line in enumerate(orig_lines):
        if block_flags[idx]:
            continue
        if line and line[0] not in " \t" and line.strip() and not line.startswith("--"):
            starts.append(idx)
    for k, s in enumerate(starts):
        e = starts[k + 1] if k + 1 < len(starts) else len(orig_lines)
        yield s, e


def scan_file(path):
    rel = path.relative_to(LEAN_ROOT).as_posix()
    orig_text = path.read_text(encoding="utf-8")
    code_text, block_flags = scan_comments(orig_text)
    orig_lines = orig_text.split("\n")
    code_lines = code_text.split("\n")
    decls = []
    pending_doc = None
    for s, e in chunks_of(orig_lines, code_lines, block_flags):
        orig_chunk = "\n".join(orig_lines[s:e])
        code_chunk = "\n".join(code_lines[s:e])
        first = orig_lines[s].lstrip()
        if first.startswith("/--") and not code_chunk.strip():
            pending_doc = orig_chunk
            continue
        matches = list(DECL_RE.finditer(code_chunk))
        if not matches:
            if not first.startswith("@["):
                pending_doc = None
            continue
        doc = pending_doc or ""
        pending_doc = None
        for m in matches:
            name = m.group(2)
            line_no = s + code_chunk[: m.start(2)].count("\n") + 1
            node_m = NODE_RE.search(doc)
            body = code_chunk[m.start():]
            decls.append({
                "node": node_m.group(1) if node_m else "",
                "name": name,
                "file": rel,
                "line": line_no,
                "sorry": bool(SORRY_RE.search(body)),
            })
    return decls, len(orig_lines)


def load_risk():
    risk = {}
    for line in PLAN.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 8 and NODE_RE.fullmatch(cells[0]):
            risk[cells[0]] = cells[6]
    return risk


def main(argv):
    files = sorted(SRC.rglob("*.lean"), key=lambda p: p.as_posix())
    decls = []
    for f in files:
        d, _ = scan_file(f)
        decls.extend(d)
    risk = load_risk()
    open_rows = sorted((d for d in decls if d["sorry"]), key=lambda d: (d["file"], d["line"]))
    proved = sum(1 for d in decls if not d["sorry"])
    rows = []
    for d in open_rows:
        rows.append(
            "| {node} |  | {name} | {file}:{line} | {risk} | SKELETON | L0 | 0 |  |  |".format(
                node=d["node"], name=d["name"], file=d["file"], line=d["line"],
                risk=risk.get(d["node"], ""),
            )
        )
    counts = "Counts: {} open sorry declarations, {} proved, {} files".format(
        len(open_rows), proved, len(files))

    if "--write" in argv:
        target = Path(argv[argv.index("--write") + 1])
        lines = target.read_text(encoding="utf-8").split("\n")
        h = next(i for i, l in enumerate(lines) if l == HEADER)
        assert lines[h + 1].startswith("|---"), "unexpected table separator"
        end = h + 2
        while end < len(lines) and lines[end].startswith("|"):
            end += 1
        lines[h + 2:end] = rows
        p = next(i for i, l in enumerate(lines) if l.startswith("Phase:"))
        if lines[p + 1].startswith("Counts:"):
            lines[p + 1] = counts
        else:
            lines.insert(p + 1, counts)
        target.write_text("\n".join(lines), encoding="utf-8")
        print("wrote {} rows and Counts line to {}".format(len(rows), target))
    else:
        print("\n".join(rows))
    print(counts)
    unnamed = sum(1 for d in open_rows if not d["node"])
    print("rows without node id: {}".format(unnamed), file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv[1:])
