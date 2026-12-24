"""Exact integer posterior summation over groups, efficient for all million distinct signal laws."""
from fractions import Fraction as F
def probability(model,t,bins,bits):
    n=model.n;bins=min(n,bins);den=1<<bits;s=model.S
    a=t.numerator*s;b=(t.denominator-t.numerator)*model.A
    ln=hn=0
    for j in range(bins):
        left=(j*n)//bins;right=((j+1)*n)//bins
        m=model.cum[right]-model.cum[left];v=model.weighted[right]-model.weighted[left]
        x=left+model.base;y=right-1+model.base
        hn-=-((m*den*a*v))//((a*v+b*m)*s)
        if x==y:ln+=m*den*a*x//((a*x+b)*s)
        else:
            xx=a*x;yy=a*y;w=x*m
            numerator=(m*y-v)*xx*(yy+b)+(v-w)*yy*(xx+b)
            ln+=den*numerator//((y-x)*(xx+b)*(yy+b)*s)
    return F(ln,den),F(hn,den)

