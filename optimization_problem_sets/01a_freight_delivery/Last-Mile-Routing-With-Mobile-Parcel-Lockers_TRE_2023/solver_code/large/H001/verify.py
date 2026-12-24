from model import *
checker=f/'solver_code/check_feasibility.py'
def verify(file):
    candidate=json.loads(file.read_bytes())
    raw=base64.b64decode(candidate['npz_base64'],validate=True)
    with np.load(io.BytesIO(raw),allow_pickle=False)as z:
        routes=decode(z)
        sol,actual=encode(routes)
        assert all(np.array_equal(z[k],v)for k,v in sol.items())
    run=subprocess.run([sys.executable,'-B',str(checker),'--strict','--scale','large','--instance-file',str(inp/'instance.json'),'--solution',str(file)],capture_output=True,check=True)
    verdict=json.loads(run.stdout)
    assert verdict['passed'] and verdict['strict'] and verdict['instance_matched'] and verdict['objective_verified']
    assert [verdict[key] for key in ('instance_sha256','array_sha256')]==task['hashes']
    assert abs(verdict['objective']-actual)<1.e-7
    return verdict
