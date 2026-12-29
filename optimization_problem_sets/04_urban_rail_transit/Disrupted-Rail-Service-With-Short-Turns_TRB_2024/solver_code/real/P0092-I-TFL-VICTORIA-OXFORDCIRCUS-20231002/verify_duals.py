"""Verify the 12 integer dual bounds on the registered terminal-pair flow relaxations."""
from pathlib import Path
from fractions import Fraction as F
import gzip, hashlib, json
if not __debug__:
    raise RuntimeError('Assertions are required')
d = Path(__file__).parent
pairs = [{'pair': [98, 110], 'filename': 'flow98_110.json.gz', 'sha': '14a844b995ba319d12a5a386579a860218435e6b70ff6c3898999e00972a2609', 'lower': 18883669205, 'scale': 1000000}, {'pair': [98, 120], 'filename': 'flow98_120.json.gz', 'sha': '2e239cd34119fb4d8968fcad33a67f9487bd1a394bbf781b3636464f4b910377', 'lower': 22115812298, 'scale': 1000000}, {'pair': [108, 110], 'filename': 'flow108_110.json.gz', 'sha': '614ba2954c7cda695e964eb188f1169b467131e897820dc19bc3b3fd3a64e00d', 'lower': 20722455054, 'scale': 1000000}, {'pair': [108, 120], 'filename': 'flow108_120.json.gz', 'sha': '9f6b4c84442a7e0c862540e18384e20ae089c3c06724c724f19122143c78d0a1', 'lower': 23038458308, 'scale': 1000000}, {'pair': [111, 110], 'filename': 'flow111_110.json.gz', 'sha': '836a192a3cf8b3b1224b44baa85ff88c1650ff5d7b40756b65f0e0f61cfa4471', 'lower': 21396503867, 'scale': 1000000}, {'pair': [111, 120], 'filename': 'flow111_120.json.gz', 'sha': 'ad89c81ab735d023603a849f9071cb17f1d97e1d38e1c2faf06f0db98049d58e', 'lower': 23774182274, 'scale': 1000000}, {'pair': [113, 110], 'filename': 'flow113_110.json.gz', 'sha': '5d0af22e3bc898c2406beabc1b64dca2909c1872768d6b2831383c81b8e0355f', 'lower': 21788562950, 'scale': 1000000}, {'pair': [113, 120], 'filename': 'flow113_120.json.gz', 'sha': '6ff7bdcc0f43608ae7dcbe90d44d612ab2ff0aa22623d0d48d808b52f3195c21', 'lower': 24179749450, 'scale': 1000000}, {'pair': [118, 110], 'filename': 'flow118_110.json.gz', 'sha': '4cb4d0ce1c794bf6828b5d37f6f120dd77f4c504abdae6b1de47a96ba618a46b', 'lower': 22918907960, 'scale': 1000000}, {'pair': [118, 120], 'filename': 'flow118_120.json.gz', 'sha': '90805b14048650d9d5d649e0ffa5463f1335b7796a120c463a2b87177ff35438', 'lower': 25499738264, 'scale': 1000000}, {'pair': [122, 110], 'filename': 'flow122_110.json.gz', 'sha': '7dc4e18a9b3d496d45caad06b068ab912c2c5efc1eea1e79a187119cc1e831c4', 'lower': 24412459085, 'scale': 1000000}, {'pair': [122, 120], 'filename': 'flow122_120.json.gz', 'sha': 'e0f378a4f13880fceeb6e84a8c302805a6af7ed5506718902b2e4a2906888e64', 'lower': 26748626317, 'scale': 1000000}]
assert len(pairs) == len(set(tuple(r['pair']) for r in pairs)) == 12
values = []
for r in pairs:
    raw = (d / r['filename']).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == r['sha']
    q = json.loads(gzip.decompress(raw))
    u = q['pi']
    assert len(u) == len(q['sense']) == len(q['b'])
    assert all((v >= 0 if t == '>' else v <= 0 if t == '<' else t == '=') for v,t in zip(u,q['sense']))
    total = q['constant'] + sum(i*j for i,j in zip(q['b'],u))
    ptr = q['ptr']
    for k,c in enumerate(q['obj']):
        total += min(0, c - sum(u[i]*a for i,a in q['ij'][ptr[k]:ptr[k+1]]))
    assert total == q['total'] == r['lower']
    values.append(F(total,q['scale']))
print('Lower bound in cost units:', min(values))
