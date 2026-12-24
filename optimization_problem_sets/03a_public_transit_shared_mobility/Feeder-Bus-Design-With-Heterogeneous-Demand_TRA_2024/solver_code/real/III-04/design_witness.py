"""Find tangent anchors and a feasible operating policy; correctness is checked with rational arithmetic."""
import json, math
from pathlib import Path
HERE=Path(__file__).resolve().parent
def original(name):return (HERE/name) if (HERE/name).is_file() else (HERE.parent/name)
p0=json.loads(original('case.json').read_text());d=p0['parameters'];weights=p0['hourly_corner_weights']
nx=256;ny=192;L=d['L'];W=d['W'];dy=W/ny
walk=d['walk_kmh'];cruise=d['bus_kmh'];lo=d['min_headway_hours'];ht=d['trunk_headway_hours'];hi=d['max_headway_hours']
ta,tb,ts=[d[k]/3600 for k in ['alight_sec','board_sec','stop_sec']]
infra,km,hr=[d[k]/d['value_of_time'] for k in ['cost_stop_hour','cost_bus_km','cost_bus_hour']]
z=hr*ts
def lines(r,t):
    b=weights[r];return [4*((1-t)*b[0][j]+t*b[1][j])/(L*W) for j in range(2)]
def pd(t):
    return [W*sum(lines(r,t))/2 for r in ['p','d']]
dp,dd=[(u-v)/(2*nx) for u,v in zip(pd(1),pd(0))]
def find(t,lower):
    x=L*t;pp,dd0=lines('p',t),lines('d',t)
    P,D=pd(t);P2=P*P-(dp*dp if lower else 0);D2=D*D-(dd*dd if lower else 0)
    A=(P+D)/(4*walk)+tb*ht*D2/2;ep=(ta+tb)*P2/2;ed=ta*D2/2
    op=(km+hr/cruise)*(W+x)
    c0,c1=pp[0]+dd0[0],pp[1]+dd0[1]
    def ld(y):return c0+(c1-c0)*(y/W)
    def R(y):return (W-y)*(ld(y)+c1)/2
    adr=[];wt=dy/2 if lower else dy
    for j in range(ny):
        l=dy*j;r=dy*(j+1);mid=(l+r)/2
        if lower:
            adr+=[(ld(l)/(4*walk),ts*(R(r)+dy*ld(r))),(ld(r)/(4*walk),ts*R(r))]
        else:
            adr.append((ld(mid)/(4*walk),ts*(R(l)+4*R(mid)+R(r))/6))
    s=8;h=k=hi
    for unused in range(180):
        old=(s,h,k);f=1/h+1/k;inv=wt*sum(math.sqrt(a/(q+(infra+z*f)/s)) for a,q in adr)
        h=max(lo,min(hi,math.sqrt((op+z*inv)/(s*(P/2+s*ep)))))
        k=max(ht,min(hi,math.sqrt((op+z*inv)/(s*(D/2+s*ed)))))
        f=1/h+1/k;s=math.sqrt(((op+z*inv)*f+infra*inv)/(A+ep*h+ed*k))
        if max(abs(v-w) for v,w in zip((s,h,k),old))<5e-13:break
    # The validator enforces capacity at both x endpoints of each policy strip.
    return [format(v,'.15g') for v in (s,h,k)]
anchors=[find(i/nx,True) for i in range(nx+1)]
policies=[find((i+.5)/nx,False) for i in range(nx)]
print(json.dumps(dict(nx=nx,ny=ny,tangent_anchors=anchors,feasible_strips=policies),indent=2))
