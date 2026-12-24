"""Search the original model's all-budget face using a conservative, sparse candidate LP."""
from array import array
import gzip,json,time,os
from collections import defaultdict
import highspy as hs
import numpy as np
from case import ROOT,S,parameters

def main():
    V,E,J,W,D,R,B=parameters()
    T=10**9; pp=[0]*len(E);left=[T]*len(V)
    for c,es in J.items():
        for i in es:
            v,*_=E[i];count,base=E[i][-2:]
            pp[i]=(81*count*T+100*base-1)//(100*base)
            left[v]-=pp[i]
    assert min(left)>=0
    # Each column consumes an audience share and supplies one campaign's revenue.
    # Even if all supplies take their smaller observed weekly values m=x=0 works.
    ws=list(W);pos={c:j for j,c in enumerate(ws)}
    edges=[i for c in ws for i in W[c]]
    lo=[-hs.kHighsInf]*len(V)+[(B[c]/S)*(1+2e-6)+1e-6 for c in ws]
    up=[x/T for x in left]+[hs.kHighsInf]*len(ws)
    h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.setOptionValue('time_limit',min(180,float(os.environ.get('ORTOPIA_REMAINING','180'))))
    h.addRows(len(lo),lo,up,0,[0],[],[])
    starts=array('i',[0]);idx=array('i');costs=array('d');coefs=array('d')
    for i in edges:
        v,c,low,high,e,*_=E[i]
        idx.extend([v,len(V)+pos[c]]);coefs.extend([1.,low*e/S]);starts.append(len(idx));costs.append(0.)
    for c in ws:
        idx.append(len(V)+pos[c]);coefs.append(1.);starts.append(len(idx));costs.append(1.)
    h.addCols(len(costs),costs,np.zeros(len(costs)),np.full(len(costs),hs.kHighsInf),len(idx),starts,idx,coefs)
    h.run();v=h.getSolution();status=h.modelStatusToString(h.getModelStatus())
    assert v.value_valid,status
    for i,x in zip(edges,v.col_value):pp[i]=max(0,int(x*T))
    # Force the exact capacity even if the numerical LP used a feasibility tolerance.
    byv=defaultdict(list)
    for i in edges:byv[E[i][0]].append(i)
    for v,es in byv.items():
        over=sum(pp[i] for i in es)-left[v]
        if over>0:
            i=max(es,key=pp.__getitem__);pp[i]-=over;assert pp[i]>=0
    with gzip.GzipFile(str(ROOT/'compact-witness.json.gz'),'wb',mtime=0) as f:
        f.write(json.dumps(dict(grid=T,shares=pp,status=status,shortage=h.getObjectiveValue(),solver='HiGHS '+h.version()),separators=(',',':')).encode())
    print('budget-face search',status,h.getObjectiveValue(),flush=True)

if __name__=='__main__':main()
