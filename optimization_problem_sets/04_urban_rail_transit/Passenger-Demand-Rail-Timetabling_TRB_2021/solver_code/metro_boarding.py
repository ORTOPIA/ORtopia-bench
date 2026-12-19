"""Station-by-station integer replay of two jointly scheduled transfer lines."""
from fractions import Fraction
import math
import time
import numpy as np


def demand_day(d,rng,services,samples):
    if services<4 or samples<2:raise ValueError('Expected several trains and multiple demand observations')
    gen=np.random.default_rng(rng.randrange(2**32))
    d['intervals']=2*services;d['boarding_grid']='two_line_frequent_service_v1'
    base=d['scenarios'];sc=[]
    for line in d['lines']:
        line.update(min_services=services-2,max_services=services,min_headway=2,max_headway=2)
    for j in range(samples):
        arrivals=[]
        for line in d['lines']:
            counts=gen.integers(1,5,size=(len(line['offset']),d['intervals']),dtype=np.int8)
            counts[-1]=0;counts[0,0]=line['capacity']
            arrivals.append(counts.tolist())
        sc.append(dict(id=j+1,probability=1/samples,arrivals=arrivals,alighting=base[j%len(base)]['alighting']))
    d['scenarios']=sc


class Timetable:
    def __init__(self,d):
        self.d=d
        self.S=len(d['scenarios']);self.T=d['intervals']
        self.prob=np.asarray([s['probability'] for s in d['scenarios']]);self.cumulative=[];self.ratios=[]
        self.external=np.zeros(self.S,dtype=np.int64)
        self.wait=np.zeros(self.S,dtype=np.int64)
        for l,line in enumerate(d['lines']):
            a=np.asarray([s['arrivals'][l] for s in d['scenarios']],dtype=np.int64)
            if a.shape!=(self.S,len(line['offset']),self.T) or np.any(a<0):raise ValueError('Invalid sample arrivals')
            self.external+=a.sum(axis=(1,2));self.wait+=np.sum(a@np.arange(self.T-1,-1,-1,dtype=np.int64),axis=1)
            self.cumulative.append(a.cumsum(axis=2))
            fractions=[[Fraction(str(x)) for x in s['alighting'][l]] for s in d['scenarios']]
            self.ratios.append((np.asarray([[x.numerator for x in row] for row in fractions]),np.asarray([[x.denominator for x in row] for row in fractions])))
        self.transfer=d['transfers']
        if len(d['lines'])!=2 or any(t['from_line']!=0 or t['to_line']!=1 for t in self.transfer):
            raise ValueError('Station batching requires the original one-way transfer between these two lines')

    def replay(self,plans,submitted=None,keep=False):
        d=self.d;S=self.S;T=self.T;exits=np.zeros(S,dtype=np.int64)
        wait=self.wait.copy();remaining=self.external.copy();transfers={};dense=[]
        if len(plans)!=2:raise ValueError('Supply both line schedules')
        if submitted is not None and len(submitted)!=S:raise ValueError('Supply every sample')
        for l,line in enumerate(d['lines']):
            times=np.asarray(plans[l]);k=len(times)
            if times.dtype.kind not in 'iu' or not line['min_services']<=k<=line['max_services'] or times[-1]>T:
                raise ValueError('Invalid train count or departure')
            gaps=np.diff(times,prepend=0)
            if np.any(gaps<line['min_headway']) or np.any(gaps>line['max_headway']):raise ValueError('Headway outside bounds')
            cap=line['capacity'];vertices=len(line['offset']);on=np.zeros((S,k),dtype=np.int64)
            material=np.empty((S,vertices,k),dtype=np.int16) if keep else None
            if submitted is not None:
                if any(len(s)!=2 for s in submitted):raise ValueError('Missing line decisions')
                values=np.asarray([s[l] for s in submitted])
                if values.shape!=(S,vertices,k) or values.dtype.kind not in 'iuf' or not np.isfinite(values).all() or np.any(values!=np.rint(values)):
                    raise ValueError('Missing or noninteger boarding quantities')
                values=values.astype(np.int64)
            num,den=self.ratios[l]
            for i in range(vertices):
                alight=(on*num[:,i,None]+den[:,i,None]-1)//den[:,i,None];on-=alight;exits+=alight.sum(axis=1)
                for tr in self.transfer:
                    if l==0 and i==tr['from_station']:
                        ratio=Fraction(str(tr['ratio']));flow=alight*ratio.numerator//ratio.denominator
                        exits-=flow.sum(axis=1)
                        dst=tr['to_station'];u=times+line['offset'][i]-line['dwell'][i]+tr['walk']-d['lines'][1]['offset'][dst]
                        transfers.setdefault(dst,[]).append((u,flow));remaining+=flow.sum(axis=1)
                        wait+=flow@np.maximum(0,T-np.maximum(1,np.ceil(u))).astype(np.int64)
                available=self.cumulative[l][:,i,:][:,times-1].copy()
                if l==1:
                    for u,flow in transfers.get(i,[]):
                        p=np.searchsorted(u,times,side='right')
                        available+=np.column_stack((np.zeros(S,dtype=np.int64),flow.cumsum(axis=1)))[:,p]
                headroom=cap-on
                if submitted is None:
                    supply=headroom.cumsum(axis=1)
                    boarded=supply+np.minimum.accumulate(np.minimum(0,available-supply),axis=1)
                    b=np.diff(boarded,prepend=np.zeros((S,1),dtype=np.int64),axis=1)
                else:
                    b=values[:,i,:]
                    if np.any(b<0) or np.any(b>headroom) or np.any(np.cumsum(b,axis=1)>available):
                        raise ValueError('Boarding exceeds its queue or available seat capacity')
                if material is not None:material[:,i,:]=b
                wait-=b@np.maximum(0,T-times);remaining-=b.sum(axis=1);on+=b
            if np.any(on):raise ValueError('Terminal passenger alighting or terminal arrivals inconsistent')
            if material is not None:dense.append(material)
        if np.any(remaining<0) or np.any(wait<0) or not np.array_equal(self.external,remaining+exits):
            raise ValueError('Whole-network passenger conservation failed')
        pwt=.5*d['tau']*self.external+d['tau']*wait+d['epsilon']*remaining
        service=sum(len(pl)*line['service_cost'] for pl,line in zip(plans,d['lines']))
        value=service+d['mu']*float(self.prob@pwt)
        saved=[[dense[l][j].tolist() for l in (0,1)] for j in range(S)] if keep else None
        return value,saved


def solve(d,deadline):
    model=Timetable(d)
    # Fixed published headway leaves one departure vector for each service count.
    # These are the same uniform-count moves as the original local search. Every
    # nonzero single-train time-shift is infeasible under the fixed headway.
    def plan(n):return list(range(2,2*n+1,2))
    plans=[plan(l['max_services']) for l in d['lines']]
    best,_=model.replay(plans);calls=1
    for l,line in enumerate(d['lines']):
        for n in range(line['min_services'],line['max_services']+1):
            if time.monotonic()>=deadline:raise TimeoutError('Joint timetable budget exhausted')
            p=list(plans);p[l]=plan(n);v,_=model.replay(p);calls+=1
            if v<best:best,plans=v,p
    value,boarding=model.replay(plans,keep=True)
    z=dict(encoding='scenario_train_boardings_v1',departure_indices=plans,boarding=boarding)
    result=dict(status='feasible_heuristic',objective_value=value,best_bound=None,mip_gap=None,
                decision_values=z,candidate_plans_evaluated=calls,method='Shared service-count and timetable search with greedy capacity-feasible boarding in each demand sample.')
    result['validation']=check(d,result,model)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    return result


def check(d,s,model=None):
    try:
        if model is None:model=Timetable(d)
        z=s['decision_values']
        if z['encoding']!='scenario_train_boardings_v1':raise ValueError('Unknown boarding encoding')
        v,_=model.replay(z['departure_indices'],z['boarding'])
        if not math.isfinite(s['objective_value']) or abs(s['objective_value']-v)>1e-5:raise ValueError('Wrong waiting-time and operating-cost objective')
        return dict(passed=True,objective_recomputed=v,demand_samples_checked=model.S,conservation_at_every_event=True)
    except (ValueError,TypeError,KeyError,IndexError,OverflowError) as e:return dict(passed=False,violation=str(e))
