"""Complete finite-state traffic feasibility checks, invoked every simulated second."""
import collections
import math


def check_actions(actions, count):
    if len(actions)!=count or any(type(a) is not int or a not in (0,1) for a in actions):
        raise ValueError('Every region requires one binary action')


def check_state(env):
    N=env.N;t=env.t
    def integer(value,label):
        if not isinstance(value,int) or value<0:raise ValueError(label)
    integer(env.generated,'Generated count domain');integer(env.completed,'Completed count domain')
    if env.completed!=len(env.finished):raise ValueError('Completed vehicle identity count')
    if any(len(x)!=env.generated for x in [env.route,env.pos,env.birth,env.wait,env.qenter]):raise ValueError('Missing vehicle state')
    if any(len(x)!=N.m for x in [env.q,env.backlog,env.moving,env.occ]):raise ValueError('Missing link state')
    if any(len(x)!=N.n for x in [env.phase,env.started,env.until,env.pending]):raise ValueError('Missing signal state')
    check_actions(env.mode,N.A);check_actions(env.last_action,N.A)
    seen=set();transit=collections.Counter()
    def vehicle(vid):
        if not isinstance(vid,int) or not 0<=vid<env.generated or vid in seen:raise ValueError('Vehicle missing/duplicate placement')
        seen.add(vid)
        for value in [env.birth[vid],env.wait[vid],env.qenter[vid]]:
            if not isinstance(value,(int,float)) or not math.isfinite(value) or value<0:raise ValueError('Vehicle time/wait domain')
        if env.birth[vid]>t:raise ValueError('Future demand anticipation')
        route=env.route[vid];p=env.pos[vid]
        if not isinstance(p,int) or not 0<=p<len(route):raise ValueError('Path position domain')
        return route,p
    for vid,(edge,due) in env.active_transit.items():
        route,p=vehicle(vid)
        if route[p]!=edge or not isinstance(due,int) or due<=t:raise ValueError('In-transit link/due-time state')
        transit[edge]+=1
    for e in range(N.m):
        integer(env.occ[e],'Occupancy domain');integer(env.moving[e],'Moving domain')
        if env.moving[e]!=transit[e]:raise ValueError('Moving vehicles do not match transit identities')
        if env.occ[e]!=len(env.q[e])+env.moving[e]:raise ValueError('Link occupancy balance')
        if env.occ[e]>N.capacity[e]:raise ValueError('Finite downstream storage')
        last=-1
        for vid in env.q[e]:
            route,p=vehicle(vid)
            if route[p]!=e or not last<=env.qenter[vid]<=t:raise ValueError('FIFO/link queue state')
            last=env.qenter[vid]
        last=-1
        for vid in env.backlog[e]:
            route,p=vehicle(vid)
            if p!=0 or route[0]!=e or env.birth[vid]<last:raise ValueError('Origin FIFO/route state')
            last=env.birth[vid]
    # Finished vehicles leave the model state. Their identity, destination and
    # uniqueness were checked when they completed; only active state is replayed.
    if seen.intersection(env.finished) or len(seen)+len(env.finished)!=env.generated:
        raise ValueError('Generated vehicle omitted/duplicate completed vehicle')
    if env.generated!=env.completed+sum(env.occ)+sum(map(len,env.backlog)):raise ValueError('Global generated/completed/network/backlog conservation')
    released=collections.Counter()
    for edge,vid in env.last_releases:
        destination=N.edges[edge]['to'];released[edge]+=1
        if t%2 or env.until[destination]>=0 or N.phase[edge]!=env.phase[destination]:raise ValueError('Red/clearance/odd-second discharge')
    for edge,count in released.items():
        if count>N.edges[edge]['lanes']:raise ValueError('Per-lane saturation discharge')
    for v in range(N.n):
        if type(env.phase[v]) is not int or not 0<=env.phase[v]<4:raise ValueError('Phase domain')
        elapsed=t-env.started[v]
        if env.until[v]<0:
            if not 0<=elapsed<=N.cp['phase_max_duration']:raise ValueError('Green age/max duration')
        elif env.until[v]<=t:raise ValueError('Clearance timer not completed')
    env.full_constraint_checks+=1
    return {'passed':True,'complete_for_selected_tex_state':True,'time':t,'vehicles_checked':env.generated,'links_checked':N.m}


def check_terminal(env):
    N=env.N
    for v in range(N.n):
        if env.until[v]<0 and not 0<=env.t-env.started[v]<=N.cp['phase_max_duration']:
            raise ValueError('Terminal truncated green exceeds maximum')
    for v,start,end,phase,reason in env.green_records:
        if not N.cp['phase_min_duration']<=end-start<=N.cp['phase_max_duration']:
            raise ValueError('Completed green min/max duration')
    for v,start,end,yellow,red in env.clearance_records:
        if yellow!=N.cp['yellow_duration'] or red!=N.cp['all_red_duration'] or end-start!=yellow+red:
            raise ValueError('Yellow/all-red duration')
    if env.full_constraint_checks!=env.t:raise ValueError('A simulation second escaped validation')
    return {'passed':True,'complete_for_selected_tex':True,'validated_seconds':env.full_constraint_checks,'generated_vehicles_checked':env.generated,'all_green_and_clearance_intervals_checked':True}
