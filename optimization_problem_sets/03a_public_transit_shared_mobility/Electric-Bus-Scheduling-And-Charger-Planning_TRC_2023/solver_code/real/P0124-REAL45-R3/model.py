from pathlib import Path as P
import json,hashlib,os,sys,math,copy
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run without -O')
HERE=P(__file__).resolve().parent
PROJECT=HERE.parents[2]
DATA=PROJECT/'data_instances'/'real'/'P0124-REAL45-R3'
ANSWER=PROJECT/'solutions'/'real'/'P0124-REAL45-R3'
INPUT=DATA/'instance.json'
RESULT=ANSWER/'reference_solution.json'
PID='P0124'
def rd(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def need(t,reason):
 if not t:raise ValueError(reason)

BASE=DATA
def pin(pid):
 need(pid==PID,'identifier')
 return dict(input_path=str(INPUT),input_sha=sha(INPUT),decision_path=str(RESULT))


import math,collections,ast,base64,zlib,gzip

pid='P0124'

def check(source,z):
 d=source['model_data'];T=d['T'];N=list(map(str,d['N']));C=d['C'];K=d['K'];st=d['start'];en=d['finish'];F=d['F'];q=d['q'];nq=d['q_next']
 need(len(set(T))==len(T)==237 and len(K)>=2 and len(C)>=2 and d['C_prime']==C and len(N)==24,'full source scale')
 need(set(d['T_s'])==set(T+list(st.values())) and set(d['T_f'])==set(T+F) and set(F)==set(en.values()),'depot domains')
 ki=d['K_i'];ar=d['T_i'];tr=d['Tprime_i'];to=d['Tf_i']
 for i in T:
  need(set(tr[i])=={j for j in T if i in ar[j]}|set(st.values()) and set(to[i])==set(ar[i]+F) and set(ki[i])<=set(K),'indexed domains')
 M=d['M'];D=d['D'];S=d['sigma'];top=d['a_upp'];bot=d['a_low'];L=d['lambda'];eps=1e-5
 need(type(z)==dict and z,'sparse vector')
 vz=collections.defaultdict(dict);parts=collections.Counter();cs=collections.Counter();ct=collections.Counter();cc=collections.Counter()
 for name,value in z.items():
  need(type(value)in(int,float)and math.isfinite(value)and value>=0,'continuous domain')
  label,keys=name[:-1].split('[');key=tuple(keys.split(','))
  need(name.endswith(']') and label in 'X Y W V G T B tau Z A'.split(),'variable name')
  if label in 'XYWVZ' or label=='A':need(int(value)==value and (label=='A'or value<=1),'binary/integer')
  vz[label][key]=value
 def val(name,*k):return vz[name].pop(k,0)
 Z={c:val('Z',c)for c in C};A={c:val('A',c)for c in C};B={i:val('B',i)for i in T}
 for c in C:
  need(A[c]<=d['charger_capacity'][c]*Z[c],'plug limit')
  parts['infrastructure']+=d['r1'][c]*Z[c]+d['r2'][c]*A[c]
 incoming=collections.defaultdict(list);out=collections.defaultdict(list);dep=collections.Counter()
 for (i,j,k),v in vz.pop('X',{}).items():
  if i in T:need(j in to[i] and k in ki[i],'outgoing arc')
  else:need(i in st.values() and j in T,'start arc')
  if j in T:need(i in tr[j] and k in ki[j],'incoming arc')
  if v:out[i].append((j,k));incoming[j].append((i,k))
 for c in C:
  need(collections.Counter(k for j,k in out[st[c]])==collections.Counter(k for i,k in incoming[en[c]]),'Eq5')
 for i in T:
  need(len(incoming[i])==len(out[i])==1 and incoming[i][0][1]==out[i][0][1],'Eqs2-4')
  h,k=incoming[i][0];j,_=out[i][0];need(B[i]<=top*D[k]+eps,'Eq8')
  dur=d['d'][i];b=d['b'][i];elapsed=dur;delay=0;energy=0;places=[]
  for c in C:
   if h==st[c]:
    need(B[i]<=D[k]-d['e_start'][i][c][k]+eps,'start SOC')
    parts['bus']+=d['l'][k];dep[c,k]+=1;elapsed+=d['t_start'][i][c]
   Y=val('Y',i,c);need(Y>=int(j==en[c]),'return charge');cc[c]+=Y
   if j==en[c]:elapsed+=d['t_end'][i][c]
   if Y:places.append(c)
   w={n:val('W',i,n,c)for n in N};g={n:val('G',i,n,c)for n in N};v={n:val('V',i,n,c)for n in N};tau=val('tau',i,c)
   need(tau<=1440 and sum(w.values())==Y and sum(g.values())<=d['D_max']*Y+eps,'Eq12/extension')
   earliest=b+dur+d['t_end'][i][c]+L
   tc=tau+earliest*Y;limit=tc+sum(g.values())/S[k]
   need(sum(q[n]*w[n]for n in N)-eps<=tc<=sum(nq[n]*w[n]for n in N)+eps,'Eq13')
   need(limit<=1440+eps,'charge horizon')
   delay+=tau;energy+=sum(g.values());seen=0
   for n in N:
    seen+=w[n];ct[c,n]+=v[n]
    need(v[n]<=seen and g[n]<=d['D_max']*w[n]+eps and (not w[n]or nq[n]+eps>=earliest),'Eqs14/15/21 start')
    if seen and q[n]+eps<limit:need(v[n]==1,'hourly occupancy')
    parts['electricity']+=d['p'][n][c]*g[n]
   if Y:
    need(B[i]-d['e_d'][i][k]-d['e_end'][i][c][k]+sum(g.values())<=D[k]+eps,'postcharge SOC')
    parts['session']+=d['Omega']
  need(len(places)<=1,'Eq15')
  c=places[0]if places else None
  for l in K:
   available=B[i]-d['e_d'][i][l]-(d['e_end'][i][c][l] if c else 0)
   need(available>=bot*D[l]*(k==l)-eps,f'Eq9 {i} {l} {available}')
   need(available+energy-top*D[l]>=-M*(l!=k or j not in F)-eps,'Eq10')
   for v in ar[i]:
    used=int(v==j and l==k);a=val('T',i,v,l);need(a<=M*used+eps,'T activation')
    need(b-d['b'][v]+dur+a+energy/S[l]+L*len(places)<=M*(1-used)+eps,'Eq6')
    det=d['t_end'][i][c]+d['t_start'][v][c]if c else d['u'][i][v]
    need(a-delay-det>=M*(used-1)-eps,'Eq7')
    nxt=d['e_start'][v][c][l]if c else d['e_u'][i][v][l]
    need(available-B[v]-nxt+energy>=M*(used-1)-eps,'Eq11')
    if used:elapsed+=a
  parts['service']+=sum(d['h'][k].values())*elapsed
 for c in C:
  need(cc[c]<=min(M,len(T))*Z[c]and all(ct[c,n]<=A[c]for n in N),'Eq19/21')
 need(not any(vz.values()),'unknown variable key')
 # Relaxed occupancy inequalities involve at most one day + one full battery/rate.
 need(M>=1440+d['D_max']/min(S.values()) and M>=max(D.values())*3,'inactive M bounds')
 return dict(objective=sum(parts.values()),components=dict(parts),departures={','.join(k):v for k,v in dep.items()},plugs=A,charge_sessions=dict(cc),trips=len(T),arcs=sum(map(len,ar.values())),eligible=sum(map(len,ki.values())),nonzero=len(z))

def normalize(y):
 z={}
 for i,v in y.items():
  if abs(v)<1e-7:continue
  if i.split('[')[0] in 'X W Y V Z A'.split():need(abs(v-round(v))<1e-6,'binary');v=round(v)
  z[i]=v
 return z
