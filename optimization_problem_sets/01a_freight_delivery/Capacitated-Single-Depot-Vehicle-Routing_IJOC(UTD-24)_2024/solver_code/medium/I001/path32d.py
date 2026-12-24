from pathlib import Path
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options detected:.*threads.*")
import json,math,time,os
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy import sparse
from numba import njit
from path31 import dp31,encode,INF,SCALE

@njit
def pool32(travel,early,late,g,load,Q,dep,end,C,p,s,lb,threshold,start,steps,limit):
 N=len(g)
 visits=np.zeros(len(load),np.uint8)
 stops=np.zeros(Q+2,np.int64)
 times=np.zeros(Q+2,np.float64)
 pos=np.zeros(Q+2,np.int64)
 rem=np.full(Q+2,Q,np.int64);prices=np.zeros(Q+2,np.int64)
 total=np.zeros(Q+2,np.int64)
 pos[0]=start;level=0;count=0;scans=0
 maxsize=Q//load.min()
 rows=np.full((limit,maxsize+1),-1,np.int64)
 while count<limit and scans<steps:
  if pos[level]>=N or rem[level]<1:
   if level==0:break
   level-=1
   visits[g[stops[level]]]=0
   continue
  v=pos[level];pos[level]+=1
  h=g[v];w=load[h]
  if visits[h] or w>rem[level]:continue
  d=dep[v] if not level else C[v,stops[level-1]]
  if d>=INF:continue
  # lb[q,v] already includes the price at v and the depot return 
  if prices[level]+d+lb[rem[level],v]>s+threshold:continue
  tm=max(early[v+1],times[level]+travel[stops[level-1]+1 if level else 0,v+1])
  if tm>late[v+1]+1.e-5:continue
  times[level+1]=tm
  prices[level+1]=prices[level]+d-p[h]
  total[level+1]=total[level]+d
  stops[level]=v
  if prices[level+1]+end[v]<=s+threshold and tm+travel[v+1,-1]<=late[-1]+1.e-5:
   rows[count,0]=total[level+1]+end[v]
   for k in range(level+1):rows[count,k+1]=stops[k]
   count+=1
   if count==limit:break
  pos[level+1]=0;rem[level+1]=rem[level]-w
  visits[h]=1;level+=1;scans+=1
 return rows[:count],pos[0],scans


