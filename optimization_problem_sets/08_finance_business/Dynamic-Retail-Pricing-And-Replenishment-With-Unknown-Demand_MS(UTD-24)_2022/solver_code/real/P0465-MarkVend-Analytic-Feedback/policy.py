"""Exact feedback is the pointwise limit of the sections below, not any single resolution.
The integer filters are compiled constants. No online model lookup or interaction with a demand oracle.
For a rational query, inspect consecutive estimates with stream; at exact reorder indifference stay.
"""
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt
# Shift offsets in units of one seventieth, and integral multipliers.
FILTER=((-195,-125,11),(-311,-289,35),(155,225,11),(225,295,11),(-125,-55,11),
        (155,225,11),(-125,-55,11),(63,133,11),(-77,-7,11),(-287,-217,11),
        (-147,-77,11),(273,343,11))
def error(n,g):
 return F(50000,g*g)
def steps(g,limit=52):
 if g%700 or g<700 or not 1<=limit<=52:raise ValueError()
 N=26*g;B=5*g;A=265*g//14;L=23*g//5;fixed=4029*g//700
 S=1003*g*g
 weights=[(l*(g//70),r*(g//70),k) for l,r,k in FILTER]
 price_term=[m*(5950*(A-m)-44132*g) for m in range(A+1)]
 W=[(B-i)*44*(S//g) for i in range(N+1)]
 for n in range(1,limit+1):
  def sample(i):
   y=i-B
   v=W[i] if i>=0 else (W[0] if n>1 else -44*y*(S//g))
   return v-max(4*y,-60*y)*(S//g)
  offset=30*g
  def pieces():
   left=sample(-offset)
   for i in range(1-offset,N+1):
    right=sample(i)
    yield left+right
    left=right
  primitive=list(accumulate(pieces(),initial=0))
  C=[sum(k*(primitive[t-l]-primitive[t-r]) for l,r,k in weights)//(264*g) for t in range(offset-A,offset+N-L+1)]
  del primitive
  H=[0]*(N+1);J=[0]*(N+1)
  stack=[(0,N,-A,N-L)]
  while stack:
   low,high,left,right=stack.pop()
   i=(low+high)//2
   l=max(left,i-A);r=min(right,i-L)
   u=l;v=C[l+A]+price_term[i-l]
   for j in range(l+1,r+1):
    z=C[j+A]+price_term[i-j]
    if z>v:v=z;u=j
   H[i]=v;J[i]=i-u
   if i>low:stack.append((low,i-1,left,u))
   if i<high:stack.append((i+1,high,u,right))
  # Target is computed without threshold, reference actions or archived policy.
  top=max(range(N+1),key=lambda i:C[i-fixed+A])
  M=price_term[fixed]+C[top-fixed+A]
  right=H[-1]
  for i in range(N,-1,-1):
   right=max(right,H[i]);W[i]=max(H[i],right-100*S)
  yield M,top-B,H,J,W
def decision(n,x,g,M,y,v,j):
 x=F(x);margin=0 if n==1 else 6
 if x>21:return dict(order=False,post=x,price=F(1),branch_known=True)
 radius=2*error(n,g)+F(44+60*n,2*g)
 delta=F(v-M,1003*g*g)+100
 order=x<-5 or x<margin and delta < -radius
 sure=order or x>=margin or delta>radius
 if order:
  level=max(F(margin),F(y,g));m=F(4029,700)
 else:
  level=x;m=F(j,g)
 return dict(order=order,post=level,price=(F(265,14)-m)*F(70,1003),branch_known=sure)
def offset(x,g):
 return max(0,min(26*g,round(F(x)*g)+5*g))
def stream(remaining,inventory):
 """The k-th rational action uses g=700*2**k. Off a tie, branch_known eventually holds.
 The stream is a definition by sections. Prefixes are evaluated only on request.
 """
 x=F(inventory);g=700
 while True:
  for M,y,H,J,W in steps(g,remaining):pass
  i=offset(x,g)
  yield g,decision(remaining,x,g,M,y,H[i],J[i])
  g*=2
def certified(remaining,inventory,eps):
 """Rational enclosure of the exact action off threshold (may not halt on a tie).
 eps is a positive rational radius. For ties use the stay limit of stream.
 """
 x=F(inventory);eps=F(eps)
 if eps<=0:raise ValueError('radius')
 if x>21:return x,x,F(1),F(1)
 for g,d in stream(remaining,x):
  if not d['branch_known']:continue
  if d['order']:
   if g*g>100000*896000000000 and F(560,g)<=eps:
    return max(x,d['post']-F(560,g)),d['post']+F(560,g),d['price'],d['price']
  elif 2*error(remaining,g)+F(44+60*remaining,g)<=(eps*F(1003,70))**2:
   return x,x,max(0,d['price']-eps),min(1,d['price']+eps)
def profit():
 """Enclosures of the exact real average value at inventory 17."""
 g=700
 while True:
  for M,y,H,J,W in steps(g):pass
  mid=(F(W[22*g],1003*g*g)+44*17)/52
  rad=error(52,g)/52
  yield mid-rad,mid+rad
  g*=2
if __name__=='__main__':
 print(next(stream(1,17)))