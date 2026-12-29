import math
def evaluate(x,d):
 y=x['native_window'];L=x['legs'];F=x['aircraft'];paths=x['paths']
 N=len(L);nf=len(F);E=y['E_undirected'];R=L+y['terminal_slots']
 assert len(R)==N+2*len(paths) and len(y['chains'])==len(paths)
 assert E[:len(x['swap_pairs'])]==x['swap_pairs']
 succ=y['n'];count=len(R)
 assert len(succ)==count and all(type(i)==int and 0<=i<count for i in succ),'successor outside L'
 assert sorted(k for c in y['chains']for k in c)==list(range(count))
 for j,u in enumerate(paths):
  a,b=N+2*j,N+2*j+1;c=y['chains'][j]
  assert c==u['legs']+[a,b] and [succ[k]for k in c]==c[1:]+[a]
  assert u['next_origin']==R[c[-3]]['dest']
  for i in (a,b):
   q=R[i]
   assert q['dep']==q['arr']==u['next_dep'] and q['original']==u['next_fleet']
   assert q['dist']==q['noncruise']==q['base_time']==0 and q['marker'] and q['tail']==u['tail']
 assert len(y['psg'])==count and all(y['psg'][i]==F[r['original']]['seats']for i,r in enumerate(R))
 assert set(d)=={'values'};sol=d['values'];used=set()
 def val(k):
  u=sol[k];used.add(k)
  assert type(u)in (float,int) and math.isfinite(u),k
  return u
 def eq(a,b,why):
  assert abs(a-b)<=1e-5,(why,a,b)
 def le(a,b,why):
  assert a<=b+1e-6,(why,a,b)
 def binary(k):
  u=val(k);assert u==0 or u==1,k
  return u
 index=range(nf)
 z=[[binary('z[%d,%d]'%(i,k))for k in index]for i in range(count)]
 assert all(sum(r)==1 for r in z)
 turns=[x['turn_minutes']]*N+[0]*(count-N)
 ub=[x['delay_cap']]*N+[0]*(count-N)
 adj=[{}for _ in R];swaps=[0]*count;paid=0
 for i,j,h in E:
  assert i<N and j<N and i!=j and j not in adj[i] and i not in adj[j]
  assert L[i]['dest']==L[j]['dest'] and L[i]['tail']!=L[j]['tail']
  assert succ[i]<N and succ[j]<N
  assert abs(L[i]['arr']-L[j]['arr'])<=30 and h==250+abs(L[i]['arr']-L[j]['arr'])
  a=binary('x[%d,%d]'%(i,j));b=binary('x[%d,%d]'%(j,i))
  assert a==b,'directed swap symmetry'
  adj[i][j]=a;adj[j][i]=b;paid+=h*(a+b);swaps[i]+=a;swaps[j]+=b
  assert z[succ[j]][R[i]['original']]>=a and z[succ[i]][R[j]['original']]>=a,'receiving fleet'
 for c in y['chains']:
  assert z[c[0]][R[c[0]]['original']]==1 and sum(swaps[i]for i in c)<=1,'first fleet or path swaps'
 ell=[];time=[];old=[];burn=[];delay=spill=0;termfuel=0
 for i,r in enumerate(R):
  o=r['original'];e=[];t=[];fired=i<N and r['observed_dep_delay']>=x['disruption_threshold_minutes']
  if fired:eq(val('ell_scalar[%d]'%i),r['observed_dep_delay'],'prescribed scalar')
  if i>=N:v0=y['nominal_marker_speed'][o]
  else:v0=r['dist']/r['base_time']
  assert v0>0
  dist=r['dist'];coeff=F[o]['coeff']
  old.append(dist*(coeff[0]*v0**2+coeff[1]*v0+coeff[2]/v0**2+coeff[3]/v0**3))
  assert swaps[i]<=1
  for k in index:
   assert abs(z[succ[i]][k]-z[i][k])<=swaps[i],'assignment consistency'
   u=z[i][k]
   a,v,tm,q,U,H2,H3,B=(val('%s[%d,%d]'%(tag,i,k))for tag in ('ell','v','t','q','U','R','H','B'))
   assert min(a,v,tm,q,U,H2,H3)>=0
   le(a,ub[i]*u,'departure bound');le(v0*u,v,'speed lower');le(v,v0*x['upper_speed_factor']*u,'speed upper')
   eq(v*q,u,'reciprocal');eq(U,v*v,'square');eq(H2,q*q,'inv square');eq(H3,H2*q,'inv cube')
   if not u:eq(q,0,'inactive reciprocal')
   eq(v*tm,dist*u,'distance')
   a1,a2,a3,a4=F[k]['coeff']
   eq(B,dist*(a1*U+a2*v+a3*H2+a4*H3),'fuel graph')
   e.append(a);t.append(tm);burn.append(B)
   if i>=N:termfuel+=B
  ell.append(e);time.append(t)
  A=val('A[%d]'%i);D=val('D[%d]'%i);s=val('s[%d]'%i)
  eq(A,r['dep']-r['arr']+sum(e[k]+t[k]+r['noncruise']*z[i][k] for k in index),'arrival')
  eq(D,max(A,0),'positive part')
  assert D>=0 and s>=0
  le(s,y['psg'][i]-sum(F[k]['seats']*z[i][k]for k in index),'printed passenger bound')
  delay+=D;spill+=s
 for i,r in enumerate(R):
  m=succ[i];o=r['original']
  for k in [i,*adj[i]]:
   g=R[k];f=g['original']
   left=R[m]['dep']*z[m][f]+ell[m][f]+(g['arr']+ub[k]+turns[k])*(1-z[m][f])
   right=(g['dep']+turns[k]+g['noncruise'])*z[k][f]+ell[k][f]+time[k][f]
   le(right,left,('own or partner turn',i,k))
  for f in index:
   if f!=o:
    le((r['dep']+turns[i]+r['noncruise'])*z[i][f]+ell[i][f]+time[i][f], R[m]['dep']*z[m][f]+ell[m][f],('other turn',i,f))
 base=math.fsum(old);excess=math.fsum(burn)-base
 le(x['kappa']*excess,x['extra_emissions_cap_fraction']*x['kappa']*base,'emissions')
 assert set(sol)==used,'missing or extraneous variable'
 score=x['delay_price']*delay+(x['fuel_price']+x['kappa']*x['carbon_price'])*excess+paid+x['spill_price']*spill
 return dict(value=score,row_count=count,real_flights=N,auxiliary_terminal_slots=count-N,all_successors_internal=True,variables=len(used),directed_swaps=len(E)*2,positive_pairs=sum(swaps)//2,turn_rows=count*nf+2*len(E),terminal_fuel=termfuel,swap_charge=paid,arrival_delay=delay,incremental_fuel=excess,passenger_component=spill,optimality_checked=False)

def check(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0179' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
            raise ValueError("Wrong instance or candidate digest")
        if packet['scope']!='native':raise ValueError('Wrong model scope')
        r=evaluate(json.loads(raw),packet['decisions'])
        assert isinstance(r,dict) and 'value'in r
        if r['value'] is not None:assert math.isfinite(float(r['value']))
        if 'native'=='batch':assert r['value'] is None and int(r['row_count'])>0
        json.dumps(r,allow_nan=False)
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError) as exc:
        return {'passed':False,'category':'invalid_candidate','reason':str(exc)[:320]or 'Invalid original-model submission'}
    r=dict(r)
    if 'native'=='blocked':
        assert r['value'] is None
        r.update(passed=False,category='certified_conflict',certificate_checked=True,optimality_checked=False,scope='model inconsistency certificate')
    else:
        r.update(passed=True,category='verified',scope='native')
        r.setdefault('optimality_checked',False)
    return r
