"""Check the complete original finite-scenario TeX, with exact z lifting."""
import math

def check_cover(d, values, objective_value, tolerance=1e-5):
    errors=[];peak=0.;count=0
    def test(group,v):
        nonlocal peak,count
        count+=1
        if not math.isfinite(v):errors.append({"group":group,"violation":"nonfinite"});return
        peak=max(peak,v)
        if v>tolerance:errors.append({"group":group,"violation":v})
    try:
        x=values['x'];v=values['v'];zg=values['z_groups'];groups=values['scenario_groups']
        if len(x)!=d['n'] or len(v)!=d['m'] or len(zg)!=len(groups):raise ValueError('decision dimensions')
        zmap={tuple(g['pattern']):z for g,z in zip(groups,zg)}
        if len(zmap)!=len(groups):raise ValueError('duplicate pattern values')
        for kind,seq in [('x',x),('v',v),('z',zg)]:
            for k,q in enumerate(seq):
                if not isinstance(q,(int,float)) or not math.isfinite(q):raise ValueError('nonfinite decision')
                test(kind+'_binary',max(0.,-q,q-1,abs(q-round(q))))
        for row,vk in zip(d['A'],v):test('1_Ax_ge_v',max(0.,vk-math.fsum(a*b for a,b in zip(row,x))))
        mass_terms=[];seen=set();link_count=0
        # Same-pattern links are identical. Check each distinct row exactly once,
        # but derive the mass from every ORIGINAL scenario probability.
        for row in d['xi']:
            key=tuple(row);zi=zmap[key];link_count+=sum(row)
            if key not in seen:
                for k,bit in enumerate(row):
                    if bit:test('2_original_scenario_link',max(0.,zi-v[k]))
                seen.add(key)
        if seen!=set(zmap):raise ValueError('extraneous or missing pattern')
        mass=math.fsum(weight*zmap[tuple(row)] for row,weight in zip(d['xi'],d['p']))
        test('3_original_probability',max(0.,1-d['epsilon']-mass))
        objective=math.fsum(a*b for a,b in zip(d['c'],x));test('objective',abs(objective-objective_value))
    except (KeyError,TypeError,ValueError,IndexError,OverflowError) as exc:
        return {"passed":False,"errors":[str(exc)]}
    return {"passed":not errors,"complete_for_selected_tex":True,"checked":count,"max_violation":peak,"errors":errors[:100],"original_scenarios_checked":len(d['xi']),"original_links_covered":link_count,"original_binary_z_domains_covered":len(d['xi']),"probability":mass,"objective_recomputed":objective,"tolerance":tolerance}
