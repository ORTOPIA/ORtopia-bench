from fractions import Fraction as F
from itertools import product
from math import inf, nextafter


def check_support(table, code):
    i,k,j = code
    if not (0 <= i < 3 and 0 <= k < 3):
        raise ValueError("invalid support")
    if i == k:
        if j not in (0,1):
            raise ValueError("invalid pure column")
        v = table[2*i+j]
        if any(table[2*n+j] > v for n in range(3)) or table[2*i+1-j]<v:
            raise ValueError("profitable pure deviation")
        return v,0
    if j != -1:
        raise ValueError("invalid mixed support")
    a,b = table[2*i:2*i+2]
    c,d = table[2*k:2*k+2]
    total = (a-c)+(d-b)
    if total == 0:
        raise ValueError("singular support")
    sign = 1 if total > 0 else -1
    # After multiplying by |total| each test is multiaffine in the six payoffs.
    # Values at the corners of an interval box therefore certify its whole interior.
    row_num = sign*(d-c)
    col_num = sign*(d-b)
    denom = abs(total)
    if min(row_num,denom-row_num,col_num,denom-col_num)<0:
        raise ValueError("inadmissible mixing coefficient")
    expected_num = sign*(a*d-b*c)
    for h in set(range(3)) - {i,k}:
        if table[2*h]*col_num + table[2*h+1]*(denom-col_num) > expected_num:
            raise ValueError("outside row is profitable")
    return expected_num/denom,sign


def verify(x,p,history):
    w=p["witness"]
    beliefs=[list(map(F,row)) for row in x["reset"]+[x["initial"]]]
    if any(sum(row)!=1 or min(row)<0 for row in beliefs) or any(min(row)<=0 for row in beliefs[:6]):
        return {"passed":False,"issues":["belief law"]}
    g=x["rewards"]
    immediate=[[sum(b[t]*F(g[t][a//2][a%2]) for t in range(len(b))) for a in range(6)] for b in beliefs]
    h=x["T"]
    codes=w["support_by_remaining"]
    digits=w["dyadic_precision"]
    if len(codes)!=h or digits!=140:
        return {"passed":False,"issues":["horizon or precision"]}
    u=1<<digits
    L=U=[F(0)]*6
    for week in codes:
        if len(week)!=len(immediate):
            raise ValueError("absent belief rule")
        next_lo,next_hi=[],[]
        for g0,c in zip(immediate,week):
            low=[v+d for v,d in zip(g0,L)]
            high=[v+d for v,d in zip(g0,U)]
            signs=set()
            for point in product(*(set((a,b)) for a,b in zip(low,high))):
                _,sign=check_support(point,c)
                signs.add(sign)
            if len(signs)!=1:
                raise ValueError("support determinant may vanish")
            a,_=check_support(low,c); b,_=check_support(high,c)
            next_lo.append(F((a*u).__floor__(),u))
            next_hi.append(F((b*u).__ceil__(),u))
        L,U=next_lo,next_hi
    lower,upper=L[-1]/h,U[-1]/h
    bias=list(map(F,w["bias"])); divisor=w["stationary_denominator"]
    stationary=w["stationary"]
    gains_low=[];gains_high=[]
    for s,(pr,pc) in enumerate(stationary):
        if sum(pr)!=divisor or sum(pc)!=divisor or min(pr+pc)<0 or len(pr)!=3 or len(pc)!=2:
            raise ValueError("invalid stationary action")
        tab=[v+bv for v,bv in zip(immediate[s],bias)]
        gains_low.append(min(sum(F(pr[i],divisor)*tab[2*i+j] for i in range(3)) for j in range(2))-bias[s])
        gains_high.append(max(sum(F(pc[j],divisor)*tab[2*i+j] for j in range(2)) for i in range(3))-bias[s])
    histories=(6**h-1)//5
    ok=(len(stationary)==len(bias)==6 and list(map(F,w["finite_value_enclosure"]))==[lower,upper]
        and min(gains_low)==F(w["uniform_lower"]) and max(gains_high)==F(w["uniform_upper"])
        and p["sense"]=="max" and p["claim"]=="finite_optimal" and lower<=upper
        and p["value"]==float((lower+upper)/2) and p["lower_bound"]==nextafter(float(lower),-inf)
        and p["upper_bound"]==nextafter(float(upper),inf) and x["variables"]==5*histories and x["constraints"]==2*histories)
    return {"passed":ok,"issues":[] if ok else ["saddle or stationary certificate"],"value":float((lower+upper)/2),
            "variables":5*histories,"constraints":2*histories}

