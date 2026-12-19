"""Public submission intake for structured equations. Reads no case or reference."""

import json
import re


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Repeated JSON key: " + key)
        result[key] = value
    return result


def read_json(data):
    if not 0 < len(data) <= 128000:
        raise ValueError("Document must fit in 128000 UTF-8 bytes.")
    return json.loads(
        data.decode("utf-8"),
        object_pairs_hook=unique,
        parse_constant=lambda t: (_ for _ in ()).throw(ValueError(t)),
    )


def check(d):
    if (
        not isinstance(d, dict)
        or set(d) != {"version", "sense", "symbols", "formulas"}
        or d["version"] != "structured-math-1"
        or d["sense"] not in ("min", "max")
    ):
        raise ValueError("Expected version, sense, symbols, formulas.")

    def validtext(s):
        return (
            isinstance(s, str)
            and bool(s.strip())
            and len(s) <= 18000
            and not any(ord(c) < 32 and c not in "\n\r\t" for c in s)
        )

    symbols = {}
    roles = {}
    if not isinstance(d["symbols"], list) or not 1 <= len(d["symbols"]) <= 256:
        raise ValueError("Declare symbols.")
    for s in d["symbols"]:
        if not isinstance(s, dict) or set(s) != {"id", "kind", "domain", "meaning"}:
            raise ValueError("A symbol needs id,kind,domain,meaning.")
        name = s["id"]
        if (
            not isinstance(name, str)
            or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name)
            or name in symbols
        ):
            raise ValueError("Invalid or duplicate symbol id.")
        if s["kind"] not in ("set", "input", "decision", "derived") or not all(
            validtext(s[f]) for f in ("domain", "meaning")
        ):
            raise ValueError("Invalid symbol declaration: " + name)
        symbols[name] = s
        roles[name] = s["kind"]
    names = set()
    used = set()
    dec = {n for n, v in roles.items() if v == "decision"}
    kinds = []
    if not isinstance(d["formulas"], list) or not 2 <= len(d["formulas"]) <= 250:
        raise ValueError("Declare indexed equation families.")
    for row in d["formulas"]:
        if not isinstance(row, dict) or set(row) != {
            "id",
            "kind",
            "scope",
            "latex",
            "uses",
            "meaning",
        }:
            raise ValueError("Each formula needs id,kind,scope,latex,uses,meaning.")
        rid = row["id"]
        if (
            not isinstance(rid, str)
            or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", rid)
            or rid in names
        ):
            raise ValueError("Invalid or duplicate formula id.")
        names.add(rid)
        k = row["kind"]
        kinds.append(k)
        if k not in ("input", "definition", "constraint", "objective") or not all(
            validtext(row[f]) for f in ("scope", "latex", "meaning")
        ):
            raise ValueError("Empty formula or invalid kind: " + rid)
        ids = row["uses"]
        if (
            not isinstance(ids, list)
            or not all(isinstance(i, str) and i in symbols for i in ids)
            or len(ids) != len(set(ids))
        ):
            raise ValueError("Unknown or duplicate symbol in " + rid)
        if k == "input" and dec.intersection(ids):
            raise ValueError("An input condition reads decisions: " + rid)
        if k != "input":
            used.update(ids)
    if (
        kinds.count("objective") != 1
        or "constraint" not in kinds
        or not dec
        or not dec <= used
    ):
        raise ValueError(
            "Require one objective, constraints, and a use of every decision."
        )
    return symbols
