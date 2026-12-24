"""Independent arithmetic witness for necessary conditions only (not infeasibility)."""
from init import *
import hashlib
assert hashlib.sha256((d/'data.npz').read_bytes()).hexdigest()=='6f739c983137ddfee3fa81c0dfaf0f91530a609c1513d02cfcc50f4fef3e2da8'
assert hashlib.sha256((d/'instance.json').read_bytes()).hexdigest()=='5b0ce4a0138541f9536d4d4cd74341aadbf650e06b8209b331277215f7e6202c'
assert np.array_equal(12+weight[drop]+weight[pick],np.full(n,12))
from proof import certify
bounds={}
for k in [22,65]:
 pi=np.asarray(json.loads(Path('pi%d.json'%k).read_text()),dtype=int)
 rows=certify(pi)
 bounds[k]={j:(length,charges)for j,length,charges in rows}
valid=sorted(set.intersection(*(set(r)for r in bounds.values())))
assert valid
dist={j:max(v[j][0]for v in bounds.values())for j in valid}
charges={j:(dist[j]+234)//235-j for j in valid}
report=dict(minimum_active_vehicles=min(valid),minimum_integer_distance=min(dist.values()),minimum_charger_windows=min(charges.values()),available_vehicles=X,available_windows=len(cs)*nt,slots_satisfied=bool(valid),infeasibility_proven=False)
print(report)
Path('necessary.json').write_text(json.dumps(report,indent=2))

