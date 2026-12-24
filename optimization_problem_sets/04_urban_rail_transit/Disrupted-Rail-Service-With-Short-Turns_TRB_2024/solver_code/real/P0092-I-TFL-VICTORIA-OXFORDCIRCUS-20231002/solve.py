"""P0092 joint terminal-circulation and constrained timetable search.
Keep the registered carry-in, clocks, replay and artifact format intact."""
from pathlib import Path
import os,sys,time,json,random,math,itertools,shutil

def search(seconds):
    import schedule as m
    from circulation import continuation
    from replay import Replay
    cfg=json.loads((m.root/'instance.json').read_bytes())
    fixed=cfg['initial_cycle_offset_and_headway']
    seed=[m.partial_state(r,*fixed[r]) for r in (0,1)]
    stocks=[p[0]for p in seed];bars=[p[1]for p in seed]
    assert stocks==cfg['initial_fleet'] and bars==cfg['initial_earliest_boundary_s']
    assert [m.T,m.E]==cfg['closure_seconds'] and list(m.control)==cfg['cut_stations']
    end=min(time.monotonic()+float(seconds)-1,time.monotonic()+float(os.getenv('DEADLINE','inf'))-time.time()-2)
    replay=Replay()
    file=m.root/'solution.json'
    stats=dict(distinct=0,physical=0,feasible=0)
    H=set(m.inputs['cost']['admissible_headways_s'])
    rng=random.Random(620092)
    seen=set()
    best=math.inf;elite=[]
    # A timetable row is an ordered tuple of (control ETA, phase).
    # Partial trips remain untouched. The last regular departure stays on a
    # recorded WTT path. All changes are subject to the native FIFO playback.
    def test(pair):
        nonlocal best
        if pair in seen:return
        seen.add(pair);stats['distinct']+=1
        jobs=[]
        for rr,row in enumerate(pair):
            prev=m.T-100
            for slot,(eta,ph) in enumerate(row):
                if eta-prev not in H:return
                if ph=='loop' and (eta-prev<180 or eta-205>=m.E):return
                if ph=='regular' and eta-205<m.E:return
                q=m.job(rr,slot,eta,ph)
                if ph=='regular' and any(t<m.E for a,b,t in zip(q['path'],q['path'][1:],q['times']) if min(a,b) in range(*m.control)):return
                jobs.append(q);prev=eta
        jobs=m.assign(jobs,stocks)
        if not jobs or not m.good_headways(jobs):return
        follow=continuation(jobs,stocks)
        if follow is None:return
        stats['physical']+=1
        res,checks=replay.assess(jobs)
        if sum(v['positive_excess'] for v in checks)>=1.e-6:return
        if abs(res['boarded']-res['alighted'])>=1.e-6:return
        stats['feasible']+=1
        cost=res['cost']
        if len(elite)<24 or cost<elite[-1][0]:
            elite.append((cost,pair));elite.sort();del elite[24:]
        if cost<best:
            answer=dict(post_termination_continuation=follow[0],terminal_peak_occupied_tracks=follow[1],
                        jobs=jobs,initial_fleet=stocks,initial_earliest_boundary_s=bars,
                        initial_phase_and_headway=fixed,result=res,recovery=checks)
            tmp=file.with_suffix('.new')
            tmp.write_text(json.dumps(answer,allow_nan=False));tmp.replace(file)
            best=cost
            print('feasible',best,stats,flush=True)

    runs=Path(os.environ['OR_ROOT'])/'runs'
    for p in sorted(runs.glob('P0092-real_*/real-*/case/solution.json'),key=lambda f:'P0092-real_7' not in str(f)):
        try:
            import hashlib
            if hashlib.sha256((p.parent/'instance.json').read_bytes()).hexdigest()!=os.environ['REAL_SHA']:continue
            s=json.loads(p.read_bytes())
            if s['initial_fleet']!=stocks or s['initial_phase_and_headway']!=fixed:continue
            rows=tuple(tuple((j['eta'],j['phase']) for j in sorted(s['jobs'],key=lambda j:j['slot']) if j['agent']==r) for r in (0,1))
            if not all(all(ph=='partial' and t==bars[r][k]+205 for k,(t,ph) in enumerate(row[:len(bars[r])])) and row[-1][0] in m.patterns[r] for r,row in enumerate(rows)):continue
        except (ValueError,KeyError,IndexError,OSError):continue
        test(rows)
    if not elite:
        opts=[]
        for rr,group in enumerate(m.candidates()):
            choices=[tuple((j['eta'],j['phase'])for j in rec[1])for rec in group if list(rec[4])==fixed[rr]]
            opts.append(sorted(choices,key=lambda row:(row[-1][0],len(row))))
        for pair in itertools.product(*opts):
            test(pair)
            if elite or time.monotonic()>=end:break
    def mutate(row,r,anchor,dx):
        first=len(bars[r])
        for z in range(12):
            a=rng.randrange(first,len(row)-1) if z or anchor is None else min(range(first,len(row)-1),key=lambda i:abs(row[i][0]-anchor))
            b=rng.randrange(a+1,len(row))
            da=row[a][0]-row[a-1][0];db=row[b][0]-row[b-1][0]
            if rng.random()<.25 and row[a][1]=='loop':
                if da+row[a+1][0]-row[a][0] in H:return row[:a]+row[a+1:]
                if da>=400:return row[:a]+((row[a][0]-200,'loop'),)+row[a:]
            h=dx if not z else rng.choice((50,-50,100,-100,db-da))
            if not h or da+h not in H or db-h not in H:continue
            if (row[a][1]=='loop' and da+h<200) or (row[b][1]=='loop' and db-h<200):continue
            return row[:a]+tuple((t+h,ph) for t,ph in row[a:b])+row[b:]
        return row
    while elite and time.monotonic()<end:
        p=list(elite[int(len(elite)*rng.random()**1.9)][1])
        for n in range(rng.choice((1,1,2,3))):
            r=rng.randrange(2);anchor=rng.randint(m.T,m.E+500);dx=rng.choice((-100,-50,50,100))
            p[r]=mutate(p[r],r,anchor,dx)
            if rng.random()<.72:p[1-r]=mutate(p[1-r],1-r,anchor,rng.choice((dx,-dx)))
        test(tuple(p))
        if len(seen)>90000:seen.clear()
    print('joint timetable',stats,best,flush=True)
    assert file.exists()
if __name__=='__main__':search(float(sys.argv[1]))
