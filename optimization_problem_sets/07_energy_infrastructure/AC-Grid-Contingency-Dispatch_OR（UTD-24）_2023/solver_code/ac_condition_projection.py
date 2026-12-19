"""Exact terminal flow, balance and overload replay for the submitted native controls."""
import math

def recompute(d, t, z, semantics, ratings=False):
    N,G,E = (d['sets'][x] for x in ('N','G','E'))
    z['flow'] = {}
    online=set(d['online']['lines'][t])
    for e in E:
        if e not in online and semantics['flow_domain'] == 'online_lines':
            z['flow'][e] = [0.0]*4
            continue
        a,b = d['connections']['line_origin'][e],d['connections']['line_destination'][e]
        vi,vj = z['v'][a],z['v'][b]
        angle = z['theta'][a]-z['theta'][b]
        r = d['line_admittance'][e]
        ge,be,ch = (r[x] for x in ('conductance','susceptance','charging_susceptance'))
        cc,ss = vi*vj*math.cos(angle),vi*vj*math.sin(angle)
        z['flow'][e] = [ge*vi**semantics['active_self_power']-ge*cc-be*ss,
                        -(be+ch/2)*vi*vi+be*cc-ge*ss,
                        ge*vj**semantics['active_self_power']-ge*cc+be*ss,
                        -(be+ch/2)*vj*vj+be*cc+ge*ss]
    z['sigma_P'] = {n:-d['loads'][n]['active'] for n in N}
    z['sigma_Q'] = {n:-d['loads'][n]['reactive']+z['b'][n]*z['v'][n]**2 for n in N}
    for g in d['online']['generators'][t]:
        n = d['connections']['generator_bus'][g]
        z['sigma_P'][n] += z['p'][g]
        z['sigma_Q'][n] += z['q'][g]
    for e in d['online']['lines'][t]:
        for n,i in [(d['connections']['line_origin'][e],0),(d['connections']['line_destination'][e],2)]:
            z['sigma_P'][n] -= z['flow'][e][i]
            z['sigma_Q'][n] -= z['flow'][e][i+1]
    if ratings:
        z['overload'] = {}
        for e in d['online']['lines'][t]:
            r = d['limits']['line_rating'][e]['normal' if t == '0' else 'emergency']
            z['overload'][e] = [max(0,math.hypot(*z['flow'][e][i:i+2])-r*z['v'][n])
                for n,i in [(d['connections']['line_origin'][e],0),(d['connections']['line_destination'][e],2)]]
