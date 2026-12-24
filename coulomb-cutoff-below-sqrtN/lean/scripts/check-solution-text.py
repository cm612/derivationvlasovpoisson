#!/usr/bin/env python3
"""Check that Solution.lean proves the statement of Challenge.lean.

Every declaration of Challenge.lean, with its docstring (for the theorem: up to `:=`), must occur in Solution.lean,
character for character and in the same namespace, and `sorry` must occur in Challenge.lean once, in Solution.lean never.
Run it in the package directory. Exit status 0 when every check passes.
"""
import re
import sys


def body(path):
    text = open(path, encoding="utf-8").read()
    match = re.search(r"(?ms)^namespace (\w+)\n(.*)^end \1$", text)
    if match is None:
        sys.exit(f"{path}: no namespace block")
    return match.group(1), match.group(2)


name, challenge = body("Challenge.lean")
name_solution, solution = body("Solution.lean")
errors = [] if name == name_solution else ["the namespaces differ"]
blocks = re.split(r"(?m)^(?=/-- )", challenge)
if not solution.startswith(blocks[0]):
    errors.append("the opening lines differ")
for block in blocks[1:]:
    is_theorem = re.search(r"(?m)^theorem ", block) is not None
    text = block[: block.rindex(":=")] if is_theorem else block.rstrip()
    if solution.count(text) != 1:
        errors.append("not repeated once in Solution.lean: " + block.splitlines()[0])
if len(re.findall(r"(?m)^\s*sorry$", challenge)) != 1:
    errors.append("Challenge.lean must contain exactly one sorry")
if re.search(r"\bsorry\b|\badmit\b|\baxiom\b|native_decide", solution):
    errors.append("forbidden word in Solution.lean")
for error in errors:
    print("error:", error)
print("declarations compared:", len(blocks) - 1)
sys.exit(1 if errors else 0)
