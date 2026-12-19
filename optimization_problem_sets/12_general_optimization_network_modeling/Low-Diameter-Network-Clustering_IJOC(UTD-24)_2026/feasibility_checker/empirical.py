"""Check the registered empirical model with authenticated coefficient files."""
import hashlib
import json
from os import environ
from pathlib import Path

import numpy as np
import base64


class Incomplete(Exception):
    pass


def require(test, reason):
    if not test:
        raise ValueError(reason)


def coefficient(folder, name):
    path = folder / name
    if not path.is_file():
        raise Incomplete("Missing coefficient file " + name + ". Supply --empirical-dir.")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(8 << 20), b""):
            digest.update(block)
    if digest.hexdigest() != DIGESTS[name]:
        raise Incomplete("Wrong coefficient digest for " + name)
    return path


def check(pid, instance, solution, scratch):
    try:
        packet = json.loads(solution.read_bytes())
        require(isinstance(packet, dict) and packet.get("instance_id", "I011") == "I011",
                "Expected the I011 empirical instance")
        decisions = packet.get("decisions")
        require(isinstance(decisions, dict) and decisions, "Missing decision variables")
        model = json.loads(instance.read_bytes())
        folder = Path(environ.get("ORTOPIA_EMPIRICAL_DIR") or instance.parent)
        score = verify(model, decisions, folder)
    except (Incomplete, OSError) as exc:
        return {"passed": None, "check_completed": False, "category": "incomplete",
                "scope": PARTIAL, "reason": str(exc)[:280]}
    except (KeyError, IndexError, ValueError, TypeError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:280]}
    return {"passed": True, "category": "verified", "optimality_checked": False,
            "scope": SCOPE, "value": score}


DIGESTS = {
    'upper_offsets.u32': '87efae5dce4aa36d8bf91cb648a52694d07a4ba792aa4c51c7e85c4a59b8cd58',
    'cliques_ge3.bin': 'ec0b6c0e36e1cddc3a9e0debbb85057d675ad30f4373198c64d0843c2eee1d02',
    'upper_neighbors.u32': '2faf0906a23960dbb88c2798bd0de3af31bc92d9874c9aada3bb35360842d796',
}

PARTIAL = "Binary encoding, vector length and cardinality only. The partition still needs the registered incidence data."
SCOPE = "Full binary set partition over singletons, edges and larger cliques in native column order."


def verify(model, decisions, folder):
    n, m, count = 214005017, 232705452, 446710518
    if model["original_input"] != "native_s1.json.gz" or model["uncompressed_bytes"] != 25039715885:
        raise Incomplete("Unrecognized native model")
    if set(decisions) == {"lambda_lsb0_base64"}:
        # Bit j of byte i represents lambda[8*i+j], starting at the least significant bit.
        raw = base64.b64decode(decisions["lambda_lsb0_base64"], validate=True)
        require(len(raw) == (count + 7) // 8 and raw[-1] >> (count % 8) == 0,
                "Wrong packed lambda length or nonzero padding")
        values = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little", count=count)
    elif set(decisions) == {"lambda"}:
        raw = decisions["lambda"]
        require(isinstance(raw, list) and len(raw) == count, "Wrong number of lambda variables")
        require(all(type(v) is int and v in (0, 1) for v in raw), "Binary lambda required")
        values = np.asarray(raw, dtype=np.uint8)
    else:
        raise ValueError("Supply decisions.lambda_lsb0_base64 or the complete decisions.lambda")
    score = int(np.count_nonzero(values))
    require(1 <= score <= n, "Invalid partition cardinality")
    offsets = np.memmap(coefficient(folder, "upper_offsets.u32"), mode="r", dtype="<u4")
    targets = np.memmap(coefficient(folder, "upper_neighbors.u32"), mode="r", dtype="<u4")
    higher = coefficient(folder, "cliques_ge3.bin").read_bytes()
    if len(offsets) != n + 1 or offsets[-1] != m or len(targets) != m:
        raise Incomplete("Unexpected upper adjacency dimensions")
    cover = values[:n].astype(np.uint32)
    for start in range(0, n, 2000000):
        stop = min(n, start + 2000000)
        lo, hi = int(offsets[start]), int(offsets[stop])
        selected = values[n + lo:n + hi].astype(bool)
        degree = np.diff(offsets[start:stop + 1])
        owners = np.repeat(np.arange(start, stop, dtype=np.uint32), degree)
        np.add.at(cover, owners[selected], 1)
        np.add.at(cover, targets[lo:hi][selected], 1)
    pos = 0
    column = n + m
    while pos < len(higher):
        k = higher[pos]
        pos += 1
        club = np.frombuffer(higher, offset=pos, count=k, dtype="<u4")
        if values[column]:
            np.add.at(cover, club, 1)
        column += 1
        pos += 4 * k
    if column != count or pos != len(higher):
        raise Incomplete("Inconsistent higher clique catalog")
    require(cover.min() == 1 and cover.max() == 1, "Every vertex must belong to exactly one selected club")
    return score

