"""Original polar decisions grouped by network condition, with exact domain validation."""
import math


ENCODING = 'original_polar_states_by_condition_v1'


def read_states(data, values):
    conditions = ['0', *data['sets']['K']]
    vertices = set(data['sets']['N'])
    generators = set(data['sets']['G'])
    lines = set(data['sets']['E'])
    if not isinstance(values, dict) or set(values) != set(conditions):
        raise ValueError('Condition identifiers differ from the physical input')
    for condition in conditions:
        state = values[condition]
        live_generators = set(data['online']['generators'][condition])
        live_lines = set(data['online']['lines'][condition])
        buses = {data['connections']['generator_bus'][g] for g in live_generators}
        domains = dict(v=vertices,theta=vertices,b=vertices,sigma_P=vertices,sigma_Q=vertices,
                       p=generators,q=generators,flow=lines,overload=live_lines)
        if condition != '0':
            domains.update(rho_plus=live_generators,rho_minus=live_generators,nu_plus=buses,nu_minus=buses)
        if not isinstance(state,dict) or set(state) != set(domains)|({'delta'} if condition!='0' else set()):
            raise ValueError('State family identifiers differ in condition '+condition)
        if condition!='0' and (type(state['delta']) not in (int,float) or not math.isfinite(state['delta'])):
            raise ValueError('Invalid common droop response')
        for family,domain in domains.items():
            block=state[family]
            if not isinstance(block,dict) or block.keys()!=domain:
                raise ValueError('Invalid equipment coordinates in '+condition+'/'+family)
            for x in block.values():
                if family in ('flow','overload'):
                    if type(x)!=list or len(x)!=(4 if family=='flow' else 2):
                        raise ValueError('Incomplete endpoint decision in '+family)
                    entries=x
                else:
                    entries=(x,)
                if any(type(v) not in (int,float) or not math.isfinite(v) for v in entries):
                    raise ValueError('Invalid numeric decision in '+family)
    return values


def from_model(model,groups,grid,attribute='X'):
    states={}
    buses,lines,generators=(grid[k] for k in ('N','E','G'))
    if isinstance(groups,PolarPositions):
        from array import array
        point=array('d',model.getAttr(attribute))
    for t in grid['T']:
        def vector(family,members):
            if isinstance(groups,PolarPositions):
                return [point[i] for i in groups.positions[t][family]]
            return model.getAttr(attribute,[groups[family][i,t] for i in members])
        def keyed(family,members):
            return dict(zip(members,vector(family,members)))
        z={name:keyed(name,buses) for name in ('v','b','sigma_P','sigma_Q')}
        z['theta']={n:0. if n==grid['ref'] else math.atan2(ss,cc) for n,ss,cc in zip(buses,vector('phase_sin',buses),vector('phase_cos',buses))}
        z['p']=keyed('p_generator',generators)
        z['q']=keyed('q_generator',generators)
        z['flow']={e:list(v) for e,*v in zip(lines,*(vector(name,lines) for name in ('p_origin','q_origin','p_destination','q_destination')))}
        online=grid['oe'][t]
        z['overload']={e:[a,b] for e,a,b in zip(online,vector('sigma_origin',online),vector('sigma_destination',online))}
        if t!='0':
            z['delta']=point[groups.positions[t]['delta']] if isinstance(groups,PolarPositions) else groups['delta'][t,].getAttr(attribute)
            live=grid['og'][t]
            for f in ('rho_plus','rho_minus'):z[f]=keyed(f,live)
            live_buses=sorted({grid['gb'][g] for g in live})
            for f in ('nu_plus','nu_minus'):z[f]=keyed(f,live_buses)
        states[t]=z
    return states


class PolarPositions:
    """Keep just the original coordinate positions once the native warm start is loaded."""
    def __init__(self,groups,grid):
        from array import array
        self.positions={}
        for t in grid['T']:
            rows=self.positions[t]={}
            families=[
                (('v','b','sigma_P','sigma_Q','phase_sin','phase_cos'),grid['N']),
                (('p_generator','q_generator'),grid['G']),
                (('p_origin','q_origin','p_destination','q_destination'),grid['E']),
                (('sigma_origin','sigma_destination'),grid['oe'][t])]
            if t!='0':
                rows['delta']=groups['delta'][t,].index
                live=grid['og'][t]
                families.extend([(('rho_plus','rho_minus'),live),
                    (('nu_plus','nu_minus'),sorted({grid['gb'][g] for g in live}))])
            for names,members in families:
                for family in names:
                    rows[family]=array('i',(groups[family][i,t].index for i in members))
        groups.clear()
