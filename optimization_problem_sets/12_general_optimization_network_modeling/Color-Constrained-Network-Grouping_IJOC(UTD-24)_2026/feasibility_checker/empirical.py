"""Check the registered empirical model with authenticated coefficient files."""
import hashlib
import json
from os import environ
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix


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
    'genome_ordinal_map.tsv': '880b0efc3971a450a2e1cadbb712d29e8c4a761296c560bcba869cf094e85268',
    'membership.u32': '23862d9a96e54cd62db0e9d11927baa9c066df50e6bd586cd79dbf8e34405022',
    'raw_degree.u32': '7f7c3507ec58c5570aa4b94051f81186390c547f83b899c29e3cdc20c4b6b3b9',
    'giant_forest_gamma.u32x2': 'cd2f250ddcc96e5d31604c241273e4d713d65ac9625a077c60df850369f8fa58',
    'forest.u32x2': 'b5751f73d8cc111b28f9f562fcbad0379a75aa4e218b58ad2823f2c75b81edd1',
    'forest_source_rows.u32': '96f7b1169300ac91c63060d1f60a09ecffb1fa81a3cfa2dc78c6f0383d23210f',
    'candidate_incidence.u32x4': 'c0d82781cc28493eaa1b3aaae22fa57066739fda8d179a0561d144fa288daee0',
}
from scipy.sparse.csgraph import connected_components, maximum_flow

PARTIAL = "Sparse selections and bridge structure only. Incident edges and the spanning forest must also be verified."
SCOPE = "Complete cut, colors, induced connectivity and both spanning trees for the registered tree-minus-one-edge encoding."


def verify(model, d, folder):
    n = model["V"]["stop"]
    total_edges = model["E"]["count"]
    root = model["E"]["root_plus_one"]
    gamma = d["gamma_selected"]
    if gamma.get("encoding") != "native_giant_tree_minus_one_actual_bridge":
        raise Incomplete("The registered sparse encoding uses a forest with one removed bridge")
    require(d["all_other_alpha_beta"] == 0 and gamma["all_other_gamma"] == 0, "Sparse variable defaults")
    require(gamma["selected_count"] == n - 2, "Gamma tree count")
    groups = [d["alpha_selected"], d["beta_selected"]]
    require(all(isinstance(a, list) and a for a in groups), "Nonempty alpha and beta required")
    require(len(groups[0]) <= len(model["C"]), "Too many selected colors")
    seen = set()
    for group in groups:
        for item in group:
            v = item["giant_local_vertex_id"]
            require(type(v) is int and 0 <= v < n and v not in seen, "Disjoint binary vertex selections")
            seen.add(v)
    bridge = gamma["excluded_bridge"]
    cut_id = bridge["giant_edge_index"]
    require(type(cut_id) is int and 0 <= cut_id < total_edges, "Invalid bridge index")
    require(len(bridge["endpoints_local"]) == 2 and
            set(bridge["endpoints_local"]) <= seen, "Both bridge endpoints must be selected")

    def table(name, width=1):
        return np.memmap(coefficient(folder, name), dtype="<u4", mode="r").reshape((-1, width))

    member = table("membership.u32").ravel()
    nodes = np.flatnonzero(member == root)
    if len(nodes) != n:
        raise Incomplete("The membership table has different component cardinality")
    colors = {}
    for line in coefficient(folder, "genome_ordinal_map.tsv").read_text(encoding="ascii").splitlines():
        name, size, offset = line.split()
        colors[name] = (int(offset), int(size))
    selected = []
    palette = []
    for group in groups:
        ids, codes = set(), set()
        for item in group:
            g = int(nodes[item["giant_local_vertex_id"]])
            require(item["global_dense_id"] == g, "Incorrect local-to-global vertex mapping")
            name = item["genome_color"]
            lo, size = colors[name]
            require(name in model["C"] and lo <= g < lo + size, "Wrong vertex color")
            if "oma_protein_id" in item:
                require(item["oma_protein_id"] == name + str(g - lo + 1).zfill(5), "Wrong vertex ID")
            ids.add(g)
            codes.add(name)
        selected.append(ids)
        palette.append(codes)
    alpha, beta = selected
    require(len(alpha) == len(palette[0]) and palette[1] <= palette[0],
            "Alpha colors must be distinct and cover every boundary color")

    # The incidence extract is complete for a vertex only when its distinct
    # registered neighbors exhaust that vertex's degree in the full graph.
    degree = table("raw_degree.u32").ravel()
    neighbors = {u: {} for u in alpha}
    for u, v, row, edge in table("candidate_incidence.u32x4", 4):
        u, v, row, edge = int(u), int(v), int(row), int(edge)
        if u in alpha:
            if member[v] != root or u == v or edge >= total_edges:
                raise Incomplete("Invalid incidence extract")
            neighbors[u][v] = (row, edge)
    if any(len(neighbors[u]) != degree[u] for u in alpha):
        raise Incomplete("The registered incidence extract does not cover every selected alpha vertex")
    cut = {(u, v): z for u, adj in neighbors.items() for v, z in adj.items() if v not in alpha}
    require({v for u, v in cut} == beta, "Beta must be the exact outer boundary")
    require(len(cut) == 1, "The submitted single bridge must be the entire cut")
    (u, v), (row, edge) = next(iter(cut.items()))
    require((bridge["source_row"], cut_id) == (row, edge)
            and set(bridge["endpoints_global"]) == {u, v}
            and {int(nodes[j]) for j in bridge["endpoints_local"]} == {u, v},
            "Bridge does not match the actual boundary edge")
    if "actual_cycle_edges" in d:
        listed = set()
        for item in d["actual_cycle_edges"]:
            a, b = item["endpoints_global"]
            require(a in alpha and b in alpha and neighbors[a].get(b) ==
                    (item["source_row"], item["giant_edge_index"]), "Incorrect cycle incidence")
            require(item["giant_edge_index"] not in listed, "Repeated cycle edge")
            listed.add(item["giant_edge_index"])

    # For the no-good family only W=alpha can have a zero left side.
    # The minimum of fixed-root min cuts is exactly the global min cut.
    require(len(alpha) >= 3, "The induced graph must have edge connectivity above one")
    col = {v: j for j, v in enumerate(sorted(alpha))}
    inside = [(col[a], col[b]) for a, adj in neighbors.items() for b in adj if b in alpha]
    require(len(inside) >= 2 * len(alpha), "Insufficient internal edges")
    rows, cols = zip(*inside)
    cap = csr_matrix((np.ones(len(rows), dtype=np.int32), (rows, cols)), shape=(len(alpha), len(alpha)))
    for sink in range(1, len(alpha)):
        require(maximum_flow(cap, 0, sink).flow_value > len(cut), "Induced cut fails the no-good family")

    # Registered forest endpoints are in global coordinates. Align them by
    # source row with the native gamma ordering before removing the bridge.
    forest = table("forest.u32x2", 2)
    source_rows = table("forest_source_rows.u32").ravel()
    tree = table("giant_forest_gamma.u32x2", 2)
    mask = member[forest[:, 0]] == root
    if (len(tree) != n - 1 or not np.array_equal(source_rows[mask], tree[:, 0])
            or not np.all(tree[1:] > tree[:-1]) or tree[-1, 1] >= total_edges):
        raise Incomplete("Inconsistent spanning-tree coefficient files")
    edges = forest[mask]
    pos = int(np.searchsorted(tree[:, 1], cut_id))
    require(pos < len(tree) and tuple(tree[pos]) == (row, cut_id)
            and set(map(int, edges[pos])) == {u, v}, "The excluded edge is not in the registered tree")
    local = np.full(len(member), -1, dtype=np.int32)
    local[nodes] = np.arange(n, dtype=np.int32)
    kept = local[np.delete(edges, pos, axis=0)]
    if np.min(kept) < 0:
        raise Incomplete("The spanning tree includes another component")
    graph = csr_matrix((np.ones(n - 2, dtype=np.uint8), (kept[:, 0], kept[:, 1])), shape=(n, n))
    count, labels = connected_components(graph, directed=False)
    chosen = local[list(alpha)]
    require(count == 2 and np.all(labels[chosen] == labels[chosen[0]]) and
            np.count_nonzero(labels == labels[chosen[0]]) == len(alpha),
            "Gamma must form a spanning tree on each side")
    return len(cut)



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

_PACKED = {'forest.u32x2': {'size': 76262272, 'sha256': 'b5751f73d8cc111b28f9f562fcbad0379a75aa4e218b58ad2823f2c75b81edd1', 'parts': [['forest.u32x2.xz.part0001', 44040192, '383e4ec8994cbb0c6a86e3fa31bd14ed3f477ff108701643be67d78516b7f618'], ['forest.u32x2.xz.part0002', 5323252, 'b0fd24037b46e1bfafaae9c7a55a1de807883cef0e1b7e35597ae074fce9ccb0']]}, 'forest_source_rows.u32': {'size': 38131136, 'sha256': '96f7b1169300ac91c63060d1f60a09ecffb1fa81a3cfa2dc78c6f0383d23210f', 'parts': [['forest_source_rows.u32.xz', 4779652, '54fcde232ec9de95a6086f5d95b78fd77acbd6185bf69d43c17e245e518e4e8f']]}, 'giant_forest_gamma.u32x2': {'size': 48161928, 'sha256': 'cd2f250ddcc96e5d31604c241273e4d713d65ac9625a077c60df850369f8fa58', 'parts': [['giant_forest_gamma.u32x2.xz', 5406856, 'a9d2ccb5d7a325f20deb02d9511c850dc34e36990c9b28db922694614395bbea']]}, 'membership.u32': {'size': 46498012, 'sha256': '23862d9a96e54cd62db0e9d11927baa9c066df50e6bd586cd79dbf8e34405022', 'parts': [['membership.u32.xz', 12149752, '8632c8a6fd05707dce6e6d3c855d5a83f86af708f7ad71ed8afa8aecb4e11630']]}, 'raw_degree.u32': {'size': 46498012, 'sha256': '7f7c3507ec58c5570aa4b94051f81186390c547f83b899c29e3cdc20c4b6b3b9', 'parts': [['raw_degree.u32.xz', 15969696, '13de27ecc3dff66328d6ff3b193ccc81dd6d7ef25e2b9bde8398db223b87e5f2']]}}
