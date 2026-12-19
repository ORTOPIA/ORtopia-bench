"""Source evidence for a whole-model proof obligation, indexed by 1-based TeX lines.

Sections partition the entire pinned document, including prose, inline formulas
and preamble definitions. Display spans and heading topics are navigation aids.
Neither heading tags nor display counts assign mathematical semantics.
"""
import argparse
import json
from pathlib import Path
import re
import sys

if __package__ and "." in __package__:
    from .. import whole_support as check
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import whole_support as check


HEADING = re.compile(r"^\s*\\(?:section|subsection|subsubsection|paragraph|subparagraph)\*?\s*\{")
BRACE = re.compile(r"\\[{}\\]|[{}]")
COMMENT = re.compile(r"\\[%\\]|(?P<comment>%.*)")
DISPLAY = re.compile(
    r"\\\\|\\\[|\\\]|\$\$|"
    r"\\(?P<action>begin|end)\s*\{(?P<env>(?:alignat|align|equation|gather|"
    r"multline|flalign|eqnarray)\*?|displaymath|aligned|alignedat|gathered|split)\}"
)
INNER_MATH = {"aligned", "alignedat", "gathered", "split"}
TOPICS = {
    "inputs": r"\b(?:parameters?|data|inputs?|sets|indices)\b|参数|集合|输入|数据|索引",
    "variables": r"\bvariables?\b|变量",
    "objective": r"\bobjectives?\b|目标",
    "constraints": r"\bconstraints?\b|约束",
    "assumptions": r"\b(?:assumptions?|scope|bounds?|domains?)\b|假设|范围|边界|定义域",
}


def without_comment(line):
    for match in COMMENT.finditer(line):
        if match.lastgroup == "comment":
            return line[:match.start()]
    return line


def heading_text(lines, start, column):
    """Extract the actual heading argument, including nested or multiline titles."""
    chunks = []
    depth = 1
    for i in range(start, len(lines)):
        fragment = lines[i][column:] if i == start else lines[i]
        for match in BRACE.finditer(fragment):
            token = match.group()
            if token == "{":
                depth += 1
            elif token == "}":
                depth -= 1
                if depth == 0:
                    chunks.append(fragment[:match.start()])
                    return " ".join(part.strip() for part in chunks).strip()
        chunks.append(fragment)
    raise ValueError(f"Unclosed source heading at L{start + 1}")


def display_spans(lines):
    # Some sources put aligned in normal text; record it when it has no outer
    # display. Other sources use aligned as layout inside an indexed display.
    pending = []
    spans = []
    for number, line in enumerate(lines, 1):
        for match in DISPLAY.finditer(line):
            token = match.group()
            if token == r"\\":
                continue
            env = match["env"] or ("$$" if token == "$$" else r"\[")
            closing = match["action"] == "end" or token == r"\]"
            if env == "$$":
                closing = bool(pending and pending[-1]["environment"] == env)
            if env in INNER_MATH:
                if closing and (not pending or pending[-1]["environment"] != env):
                    # Bare end{aligned} occurs in P0274. Its raw formula rows
                    # remain indexed by their original section, without an
                    # invented opening delimiter or display start line.
                    continue
                if not closing and pending:
                    continue
            if closing:
                if not pending or pending[-1]["environment"] != env:
                    raise ValueError(f"Unexpected display delimiter {token} at L{number}")
                pending.pop()["last"] = number
            else:
                span = {"first": number, "environment": env}
                spans.append(span)
                pending.append(span)
    if pending:
        raise ValueError(f"Unclosed display at L{pending[-1]['first']}")
    return spans


def build_source_basis(pid, folder):
    """Return the complete source index for one catalogue folder, checking its digest."""
    path = Path(folder) / "mathematical_model.tex"
    data = path.read_bytes()
    digest = check.source_digest(data)
    pins = json.loads((check.HERE / "whole/sources.json").read_bytes())
    if digest != pins[pid]:
        raise ValueError(f"{pid}: mathematical_model.tex differs from the reviewed source")
    lines = [without_comment(line) for line in data.decode("utf-8-sig").splitlines()]
    if not lines:
        raise ValueError(f"{pid}: empty reference source")
    sections = []
    for i, line in enumerate(lines):
        match = HEADING.match(line)
        if match:
            heading = heading_text(lines, i, match.end())
            topics = [key for key, pattern in TOPICS.items() if re.search(pattern, heading, re.I)]
            sections.append({"first": i + 1, "heading": heading, "topics": topics})
    if not sections or sections[0]["first"] > 1:
        sections.insert(0, {"first": 1})
    for section, following in zip(sections, sections[1:]):
        section["last"] = following["first"] - 1
    sections[-1]["last"] = len(lines)
    return {"problem": pid, "source": "mathematical_model.tex", "sha256": digest,
            "line_count": len(lines), "sections": sections, "displays": display_spans(lines)}


def main():
    folders = check.problem_dirs()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", choices=sorted(folders), metavar="ID")
    args = parser.parse_args()
    if args.problem:
        result = build_source_basis(args.problem, folders[args.problem])
    else:
        result = {pid: build_source_basis(pid, folder) for pid, folder in sorted(folders.items())}
    print(json.dumps(result, ensure_ascii=True, indent=2))


if __name__ == "__main__":
    main()
