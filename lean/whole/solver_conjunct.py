"""Locate a row in a parenthesized, right-associated conjunction.

The only value used by the proof generator is a sequence of projections.
Lean checks both that the projection is valid and that the row proves
the intended fact. A missing marker or malformed group disables the hint.
"""
import re


def projection(rows, pattern):
    depth = 0
    cuts = []
    for index, token in enumerate(rows):
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
            if depth < 0:
                return None
        elif token == "∧" and depth == 1:
            cuts.append(index)
    if depth != 0:
        return None
    start = 0
    for i, stop in enumerate([*cuts, len(rows)]):
        if re.search(pattern, rows[start:stop]):
            return ".2" * i + (".1" if i < len(cuts) else "")
        start = stop + 1
    return None
