"""Asymmetric Cournot EPEC with a connected graph of competing retailers."""
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path
import numpy as np

PARENT='decda457fd55111868c2b5a7e7a8c77f691767b2bdebf0a2c80ce3ac9aed7bd5'
METHOD='cournot_retailer_complementarity_and_global_deviation_bounds'
PRICE=1<<20
QUANTITY=1<<28
DEN=1024


def generate(rng,small):
    n,m=(7,3) if small else (1_000_003,6)
    # Each direction can have a different competitive influence. Regional
    # shortcuts need not be reciprocal. The two ring neighbors ensure reachability.
    jump=rng.integers(2,min(n//2+1,45),(2,n),dtype='i2')
    a=dict(eta_ticks=rng.integers(12,16,n,dtype='i2'),intercept_ticks=rng.integers(28,210,n,dtype='i2'),
           own_ticks=rng.integers(52,91,n,dtype='i2'),cross_ticks=rng.integers(6,21,(4,n),dtype='i2'),
           jump=jump,cost_ticks=rng.choice(np.arange(24,68,dtype='i2'),size=m,replace=False))
    d=dict(retailers=n,manufacturers=m,products=1,demand_risk_sigma='1/2',
           primitive_units='a_i, H_i, c_m in sixteenths; G_ij in sixty-fourths; eta_i in sixteenths; gamma_i=2*(1-eta_i).',
           original_scope='Manufacturers choose nonnegative Cournot quantities. One wholesale price clears the unique retail equilibrium. At retail, prices are the endogenous inverse-demand outcomes, not independent controlled quotes.',
           paper_difference='The archived large uses one product. We retain it and use four heterogeneous crossed quantities per retailer on a connected regional network. Other cross effects are zero. The generated demand matrix is strictly diagonally dominant. The original asymmetric decentralized equilibrium and all nonnegative unilateral manufacturer deviations are retained.',
           certificate_semantics='For an exact clearing candidate, certify a bound on the maximum profitable unilateral deviation over all continuous wholesale prices and production quantities. A positive bound is an approximate equilibrium guarantee. The optimal residual has universal lower bound zero.')
    return d,a


class Market:
    def __init__(self,a):
        self.a={k:np.array(a[k],copy=False) for k in a}
        n=len(a['eta_ticks'])
        line=np.arange(n,dtype='i4')
        self.neighbors=np.array([(line+1)%n,(line-1)%n,(line+a['jump'][0])%n,(line-a['jump'][1])%n],dtype='i4')
        self.b=4*a['eta_ticks'].astype('i8')*a['intercept_ticks']
        self.d=8*a['eta_ticks'].astype('i8')*a['own_ticks']
        self.e=a['eta_ticks'].astype('i8')*a['cross_ticks']
        self.cost=a['cost_ticks'].astype('i8')*(PRICE//16)
        self.cap=int(self.b.max())*(PRICE//DEN)
        self.cache={}
        self.evals=0

    def checks(self):
        n=len(self.b)
        # Check positive definiteness of the symmetric part of the original
        # unscaled B+H by Gershgorin using exact integer sums (unit 1/64).
        cross=self.a['cross_ticks'].astype('i8')
        incoming=np.zeros(n,'i8')
        for j in range(4):np.add.at(incoming,self.neighbors[j],cross[j])
        row_max=int(self.e.sum(axis=0).max());diag_min=int(self.d.min())
        return dict(symmetric_part_positive_definite=bool(np.all(16*self.a['own_ticks'].astype('i8')>cross.sum(axis=0)+incoming)),
                    coupled_fixed_point_and_strict_monotonicity=bool(2*row_max<diag_min),
                    positive_risk_adjustment=bool(np.all((self.a['eta_ticks']>0)&(self.a['eta_ticks']<16))),
                    distinct_real_rivals=bool(all(np.all(self.neighbors[i]!=self.neighbors[j]) for i in range(4) for j in range(i))),
                    asymmetry=bool(np.any(self.e[0]!=np.roll(self.e[1],-1))),
                    heterogeneous_markets=bool(np.ptp(self.b)>0 and np.ptp(self.cost)>0),
                    exact_int64_bounds=bool(max(abs(self.b))*QUANTITY<2**48 and n*QUANTITY*4<2**60))

    def evaluate(self,price,steps=12):
        """Outward solution of all FOCs on the exact original continuous quantities."""
        p=int(price);steps=int(steps)
        if not 0<=p<=self.cap or not 0<=steps<=64:raise ValueError('Invalid evaluation')
        key=p,steps
        if key in self.cache:return self.cache[key]
        rhs=self.b*QUANTITY-p*(DEN*QUANTITY//PRICE)
        lo=np.zeros(len(rhs),'i8')
        hi=np.maximum(0,-np.floor_divide(-rhs,self.d))
        for _ in range(steps):
            upper=np.zeros(len(rhs),'i8');lower=np.zeros_like(upper)
            for e,j in zip(self.e,self.neighbors):
                upper+=e*hi[j];lower+=e*lo[j]
            newlo=np.maximum(lo,np.maximum(0,(rhs-upper)//self.d))
            newhi=np.minimum(hi,np.maximum(0,-np.floor_divide(-(rhs-lower),self.d)))
            if np.any(newhi<newlo):raise ArithmeticError('Crossed continuous response enclosure')
            if np.array_equal(newhi,hi) and np.array_equal(newlo,lo):break
            lo,hi=newlo,newhi
        val=(int(lo.sum()),int(hi.sum()))
        self.cache[key]=val;self.evals+=1
        return val

    def candidate(self,p):
        # Exact market clearing even when the true continuous retailer response
        # is not rational: y_i is this exact rational share of sum_j x_j(p).
        p=int(p)
        shares=np.maximum(0,p-self.cost)
        if int(shares.sum())==0:shares=np.ones(len(shares),'i8')
        return p,tuple(map(int,shares))

    def regret(self,p,weights,knots,steps=12):
        p=int(p);W=sum(map(int,weights));knots=list(map(int,knots))
        if (W<=0 or len(weights)!=len(self.cost) or min(weights)<0 or len(knots)<2 or knots!=sorted(set(knots))
            or knots[0]!=int(self.cost.min()) or knots[-1]!=self.cap or not 0<=p<=self.cap):
            raise ValueError('Incomplete global deviation domain')
        qlo,qhi=self.evaluate(p,steps)
        samples=[self.evaluate(k,steps) for k in knots]
        lo=[];hi=[];critical=[]
        for weight,c in zip(weights,map(int,self.cost)):
            s=F(int(weight),W);others=(1-s)*qlo
            bases=[s*(p-c)*q for q in (qlo,qhi)]
            current_lo,current_hi=min(bases),max(bases)
            top=F(0);bottom=F(0);worst=0
            for h,(left,right) in enumerate(zip(knots,knots[1:])):
                if right<=c:continue
                deviation=max(F(0),samples[h][1]-others)
                upper=(right-c)*deviation
                if upper>top:top,worst=upper,h
                # At a sampled wholesale price above cost either a nonnegative
                # best-response deviation is feasible or the zero output earns zero.
                lower=max(F(0),samples[h][0]-(1-s)*qhi)*max(0,left-c)
                bottom=max(bottom,lower)
            lo.append(max(F(0),bottom-current_hi)/(PRICE*QUANTITY))
            hi.append(max(F(0),top-current_lo)/(PRICE*QUANTITY))
            critical.append(worst)
        return lo,hi,critical


def dimensions(d):
    n,m=d['retailers'],d['manufacturers']
    return dict(variables=n+m+1,constraints=2*n+1,retailer_quantity_decisions=n,
                manufacturer_quantity_decisions=m,common_price=1,
                unique_market_clearance=1,unique_retail_margin_inequalities=n,
                unique_complementarity_equalities=n,cross_demand_arcs=4*n,
                per_manufacturer_global_deviation_problems=m)


