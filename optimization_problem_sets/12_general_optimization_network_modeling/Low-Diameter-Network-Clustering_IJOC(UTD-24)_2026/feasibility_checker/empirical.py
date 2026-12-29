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
        folder = (Path(environ["ORTOPIA_EMPIRICAL_DIR"]) if environ.get("ORTOPIA_EMPIRICAL_DIR")
                  else _coefficient_folder(instance, scratch))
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



def _coefficient_folder(instance, scratch):
    import hashlib
    import lzma
    from pathlib import Path
    import shutil
    source = instance.parent
    target = Path(scratch) / 'coefficients'
    target.mkdir(exist_ok=True)
    for name, digest in DIGESTS.items():
        if (source / name).is_file():
            shutil.copyfile(source / name, target / name)
            continue
        spec = _PACKED.get(name)
        if spec is None:
            return source
        decoder = lzma.LZMADecompressor(memlimit=128 * 1024**2)
        count = 0
        h = hashlib.sha256()
        with (target / name).open('wb') as output:
            for part, size, checksum in spec['parts']:
                path = source / part
                if not path.is_file() or path.stat().st_size != size:
                    raise ValueError('Missing or truncated coefficient part ' + part)
                raw = path.read_bytes()
                if hashlib.sha256(raw).hexdigest() != checksum:
                    raise ValueError('Coefficient checksum mismatch: ' + part)
                while True:
                    chunk = decoder.decompress(raw, max_length=4 * 1024**2)
                    raw = b''
                    count += len(chunk)
                    if count > spec['size']:
                        raise ValueError('Unexpected coefficient length')
                    h.update(chunk)
                    output.write(chunk)
                    if decoder.needs_input or decoder.eof:
                        break
        if (not decoder.eof or decoder.unused_data or count != spec['size']
                or h.hexdigest() != digest):
            raise ValueError('Invalid coefficients for ' + name)
    return target

_PACKED = {'upper_neighbors.u32': {'size': 930821808, 'sha256': '2faf0906a23960dbb88c2798bd0de3af31bc92d9874c9aada3bb35360842d796', 'parts': [['upper_neighbors.u32.xz.part0001', 44040192, '3bea1c44bdf391ed996ba3d0a96815528ddea582da70d6d0c9c131538c76cd91'], ['upper_neighbors.u32.xz.part0002', 44040192, '6d7ac487a78c210b5d5507500f2593872bae6280c7646cc1e3b998cfa76adab0'], ['upper_neighbors.u32.xz.part0003', 44040192, 'dba41eaf8e77f7b35350b35a5f183edfe448760a2338ab197125ecb42beb0e74'], ['upper_neighbors.u32.xz.part0004', 44040192, '2042391fb16f3b3093e920f8db5316a1018cea1bcecf4c2beb5e3ca066a9894b'], ['upper_neighbors.u32.xz.part0005', 44040192, '8381a44f8ddd1d6a30f2b5674fc54ef42ae43573f7472b60bb20a71c3023d62f'], ['upper_neighbors.u32.xz.part0006', 44040192, '60143b919700dbf5762f693bf76533ac46f0c864355bebed782ec17aa012f8c9'], ['upper_neighbors.u32.xz.part0007', 44040192, '10713ea7bb940b97919a136a607df2010184534fb6b57697591b08d201d4ddf7'], ['upper_neighbors.u32.xz.part0008', 44040192, 'aa8752fbc2d358d9307b7364351fb6cdc7e888e16a88127b5e519e57c3731f76'], ['upper_neighbors.u32.xz.part0009', 26164640, '40d09c084ffa7182d2246f551e89653d7c3451b5a282b3fc8a79dfca028fba14']]}, 'upper_offsets.u32': {'size': 856020072, 'sha256': '87efae5dce4aa36d8bf91cb648a52694d07a4ba792aa4c51c7e85c4a59b8cd58', 'parts': [['upper_offsets.u32.xz', 41863928, '7a756c16e6459c1bd91071a8d862990519f05d23abc09b660fd74cd8095eec62']]}}
