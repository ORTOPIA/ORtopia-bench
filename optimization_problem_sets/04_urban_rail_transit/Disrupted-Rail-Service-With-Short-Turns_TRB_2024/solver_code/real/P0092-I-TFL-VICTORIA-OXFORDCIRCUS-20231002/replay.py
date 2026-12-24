from pathlib import Path
import numpy as np
import collections,csv,gzip,json,functools
import schedule as m
s=m.s
# Cache closed-form piecewise uniform arrival integrals for each observed clock.
class Demand:
    def __init__(self,normal):
        mapping=m.read('station-periods.json');idx={v[0]:j for j,v in enumerate(mapping['stations'])}
        a=np.zeros((105,2,16,16))
        with gzip.open(s/'vic-monday-od.csv.gz','rt',encoding='utf-8-sig') as f:
            for row in csv.DictReader(f):
                assert row['line']=='_VIC'
                tm=mapping['periods'][row['qhr_o']][:4];q=int(tm[:2])*4+int(tm[2:])//15
                o,d=idx[row['mode_mnlc_o']],idx[row['mode_mnlc_d']]
                a[q,int(d>o),o,d]+=float(row['vol'])/900
        self.a=np.repeat(a,15,axis=0)
        if not normal:
            zones=[0]*5+[-1]*2+[1]*9
            for o in range(16):
                for d in range(16):
                    if zones[o]==-1 or zones[o]!=zones[d]:self.a[m.T//60:m.E//60,:,o,d]=0
        n=len(self.a)
        self.qq=np.concatenate([np.zeros((1,2,16,16)),np.cumsum(self.a*60,axis=0)])
        self.mm=np.concatenate([np.zeros((1,2,16,16)),np.cumsum(self.a*(60*np.arange(n)[:,None,None,None]+30)*60,axis=0)])
    @functools.lru_cache(maxsize=None)
    def cum(self,t,rr,o):
        q,u=divmod(t,60);a=self.a[q,rr,o]
        return self.qq[q,rr,o]+u*a,self.mm[q,rr,o]+u*(q*60+u/2)*a
class Replay:
    def __init__(self):
        self.normal=Demand(True);self.actual=Demand(False);self.cp=m.inputs['cost']['cost_parameters'];self.ms=m.inputs['cost']['mass_parameters'];self.baseline=[]
        for r,g in enumerate(m.ref):
            for i,x in enumerate(g):
                self.baseline.append({'agent':r,'path':m.full[r],'times':x['times'],'id':10000*r+1000+i,'phase':'regular'})
        self.start=min(j['times'][0] for j in self.baseline)
        self.q0=self.eval(self.baseline,True,m.T)['queue'];self.bl=self.eval(self.baseline,True)['left']
        self.rmatch={(j['agent'],tuple(j['times'])):j for j in self.baseline}
    def eval(self,jobs,normal=False,cut=None):
        dr=self.normal if normal else self.actual; start=self.start if normal else m.T
        q=np.zeros((2,16,16)) if normal else self.q0.copy()
        prev=np.full((2,16),start);load={j['id']:np.zeros(16) for j in jobs};events=[];left={}
        wait=0.;energy=0.;op=0.;board=0.;alight=0.;peak=0.
        for j in jobs:
            rr=j['agent'];kturn=len(m.outpath[rr]) if j['phase']=='loop' else 0
            if j['phase']!='regular':op+=self.cp['short_turning_cost_gbp_per_train']
            for k,(o,t) in enumerate(zip(j['path'],j['times'])):
                if start<=t and (cut is None or t<=cut):events.append((t,j['id'],k,1-rr if k<kturn else rr,o,j))
        for t,jid,k,rr,o,j in sorted(events):
            z=q[rr,o];t0=int(prev[rr,o]);c,cm=dr.cum(t,rr,o);p,pm=dr.cum(t0,rr,o);inc=c-p
            wait+=float((z*(t-t0)+t*inc-(cm-pm)).sum());z+=inc;prev[rr,o]=t;on=load[jid]
            alight+=on[o];on[o]=0
            dest=sorted({v for v in j['path'][k+1:] if v!=o and int(v>o)==rr})
            if dest:
                eligible=z[dest];tot=eligible.sum();amount=eligible*min(1.,max(0.,1128-on.sum())/tot) if tot>0 else eligible
                on[dest]+=amount;z[dest]-=amount;board+=amount.sum()
            peak=max(peak,on.sum());left[(jid,o)]=float(z.sum())
            if k+1<len(j['path']) and (v:=j['path'][k+1])!=o:
                a=min(o,v);energy+=self.cp['energy_price_gbp_per_kwh']*m.inputs['energy_kwh_per_ton'][a]*(self.ms['train_tare_mass_metric_tons']+self.ms['passenger_with_belongings_metric_tons']*on.sum())
                op+=self.cp['distance_based_operating_cost_gbp_per_m']*m.inputs['distance_m'][a]+self.cp['time_based_operating_cost_gbp_per_s']*(j['times'][k+1]-t)
        if cut is not None:
            for rr in range(2):
                for o in range(16):q[rr,o]+=dr.cum(cut,rr,o)[0]-dr.cum(int(prev[rr,o]),rr,o)[0]
        return dict(queue=q,left=left,waiting_seconds=float(wait),cost=float(wait*self.cp['passenger_waiting_time_gbp_per_h']/3600+energy+op),energy=float(energy),operations=float(op),boarded=float(board),alighted=float(alight),peak_load=float(peak),residual_onboard=float(sum(v.sum() for v in load.values())))
    def assess(self,jobs):
        res=self.eval(jobs);checks=[]
        for rr in range(2):
            j=max((j for j in jobs if j['agent']==rr),key=lambda j:j['eta']);b=self.rmatch[(rr,tuple(j['times']))]
            delta=[res['left'][j['id'],o]-self.bl[b['id'],o] for o in range(16)]
            checks.append({'job':j['id'],'baseline_job':b['id'],'max_excess':max(delta),'positive_excess':sum(max(0,x) for x in delta)})
        del res['queue'],res['left']
        return res,checks
