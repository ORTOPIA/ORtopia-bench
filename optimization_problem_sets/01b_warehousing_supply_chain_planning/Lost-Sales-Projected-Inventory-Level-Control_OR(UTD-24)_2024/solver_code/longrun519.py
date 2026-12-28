"""Exact infinite-average P0519 for the registered one-period, three-demand cases.

Proof scope and the stop-loss identities are given in longrun519.md.
The integer lattice is a certificate partition, not an admissibility rule.
"""
from fractions import Fraction as F
from collections import deque


def require(test, msg):
    if not test:
        raise ValueError(msg)


def _law(data):
    require(data['lead_time'] == 1 and data['demand'] == [0, 1, 2],
            "This proof is for lead time one and demand support {0,1,2}")
    require(len(data['masses']) == 3, "Expected three probabilities")
    P = tuple(F(str(z)) for z in data['masses'])
    h, p = (F(str(data[k])) for k in ('holding', 'lost'))
    require(min(P) > 0 and sum(P) == 1 and min(h,p) > 0,
            "Expected exact positive probabilities and costs")
    require(not any(k in data for k in ('order_cap','horizon')),
            "A finite instance needs a separate certificate")
    require(data.get("scope") == "long_run_continuous" and data.get("initial_inventory") == 0
            and data.get("order_domain") == "nonnegative_real" and data.get("demand_process") == "iid",
            "Expect empty stock, real-valued orders and independent demands")
    return P,h,p


def _charges(law,M):
    P,h,p = law
    return [sum(prob*(h*max(i-d,0)+p*max(d-i,0)) for d,prob in enumerate(P))
            for i in range(M+3)]


def _linear_solve(matrix):
    for j in range(len(matrix)):
        k = next((i for i in range(j,len(matrix)) if matrix[i][j]),None)
        require(k is not None, "Singular policy system")
        matrix[j],matrix[k] = matrix[k],matrix[j]
        pivot = matrix[j][j]
        matrix[j] = [z/pivot for z in matrix[j]]
        for i,row in enumerate(matrix):
            if i != j and row[j]:
                matrix[i] = [v-row[j]*u for u,v in zip(matrix[j],row)]
    return [row[-1] for row in matrix]


def _next(i,q,d):
    return max(i-d,0)+q


def _all_proposal(law,M):
    P,h,p = law
    cost = _charges(law,M)
    # Search only. Every vertex of the unbounded real domain is covered below.
    scores = [float(z) for z in cost]
    weight = [float(z) for z in P]
    v = [0.]*(M+1)
    for _ in range(160):
        u,policy = [],[]
        for i in range(M+1):
            value,order = min((scores[i]+sum(w*v[_next(i,q,d)] for d,w in enumerate(weight)),q)
                              for q in range(M-i+1))
            policy.append(order)
            u.append(value)
        u = [x-u[0] for x in u]
        if max(abs(a-b) for a,b in zip(v,u)) < 1e-11:
            break
        v = u
    A = []
    for i,q in enumerate(policy):
        row = [F(1)] + [F(i==j) for j in range(1,M+1)] + [cost[i]]
        for d,w in enumerate(P):
            y = _next(i,q,d)
            if y:
                row[y] -= w
        A.append(row)
    g,*bias = _linear_solve(A)
    return policy,dict(value=str(g),bias=['0']+list(map(str,bias)),
                       extension="linear between consecutive integer knots, constant to the right")


def _all_check(law,policy,proof):
    require(isinstance(policy,list) and 3 <= len(policy) <= 65 and
            all(type(q) is int and q >= 0 for q in policy), "Malformed policy certificate")
    M = len(policy)-1
    require(set(proof)=={'value','bias','extension'} and proof['extension']==
            "linear between consecutive integer knots, constant to the right",
            "Bias extension changed")
    require(len(proof['bias']) == M+1, "Incomplete bias certificate")
    v = [F(x) for x in proof['bias']]
    g = F(proof['value'])
    P,h,p = law
    cost = _charges(law,M)
    for i in range(M+3):
        for q in range(M+1):
            expr = cost[i] + sum(w*v[min(M,_next(i,q,d))] for d,w in enumerate(P))
            require(expr >= g + v[min(i,M)], "Bellman inequality violated")
            if i<=M and q==policy[i]:
                require(i+q<=M and expr==g+v[i], "Policy does not attain equality")
    # Exact equality at each integer state keeps the empty-start chain in the knots.
    require(all(i+q<=M for i,q in enumerate(policy)), "Policy exits the certified set")
    return g


def _pil_case_zero(law):
    # Supporting inequalities for t=0, using the one-unit shortfall when t<0.
    (a,b,c),h,p = law
    mu = b+2*c
    require(mu>1,"This supporting certificate requires mean demand above one")
    t0 = 3-mu
    den = 1+a*c
    base = h*(t0-mu)+(h+p)*c*c/den
    right = h-(h+p)*c*(b+c)/den
    width = F(1,3)
    require((1+b+c)*width<=1-c, "No common reset in the central interval")
    ratio = c-(1-c)*(mu-1)/width
    require(0<=ratio<=1, "Invalid tail coefficient")
    # E Z >= a*c*ratio*(-t) for t<0. Equality in the support at t=0.
    left = right-(h+p)*b*a*c*ratio/den
    require(left <= 0 <= right, "Kink at zero fails the global slope test")
    return t0,base,dict(type="zero_shift",central_width=str(width),
                       shortfall_ratio=str(ratio),left_slope=str(left),right_slope=str(right))


def _pil_case_chain(law,word):
    # Certify a global supporting pair via a finite chain of stop-loss transforms.
    (a,b,c),h,p = law
    mu = b+2*c
    require(isinstance(word,str) and 1<=len(word)<=64 and set(word)<=set('12'),
            "Invalid stop-loss chain")
    # Threshold k = u+v*t. R(0) >= A+B*t-D*R(0)-E*Z+w*R(k).
    A=B=D=E=u=v=F(0)
    w=F(1)
    steps=[]
    for branch in word:
        A+=w*c*(1-u)
        B-=w*c*(1+v)
        D+=w*c*(1-c)
        E+=w*b*(1-b)
        one = (u/c,(v+1)/c)
        two = ((1-u)/(1-c),(-1-v)/(1-c))
        steps.append((u,v,two if branch=='1' else one))
        if branch=='1':
            u,v=one
            w*=b*c
        else:
            u,v=two
            w*=c*(1-c)
    require(v!=-1,"No isolated contact")
    shift=(1-u)/(1+v)
    require(0<shift<1,"No interior contact")
    for uu,vv,(uw,vw) in steps:
        require(0<=uu+vv*shift<=1-shift and uw+vw*shift>=1-shift,
                "Nonzero omitted term at the proposed target")
    require(b*(1+D)>=c*E,"Shortfall slack has the wrong sign")
    # A right support uses paths ending in 02, 012, 0112.
    prob=a*c*(1+b+b*b)
    left=h+(h+p)*c*B/(1+D)
    right=left-(h+p)*c*w*prob*(1+v)/(1+D)
    require(left<=0<=right, "Contact does not bracket zero slope")
    U=3-mu+shift
    C=h*(U-mu)+(h+p)*c*(A+B*shift)/(1+D)
    return U,C,dict(type="stop_loss_contact",word=word,shift=str(shift),atom_lower=str(prob),
                    left_slope=str(left),right_slope=str(right),
                    support=list(map(str,(A,B,D,E,w,u,v))))


def _pil_search(law):
    try:
        return _pil_case_zero(law)
    except ValueError:
        pass
    # Breadth-first search for an exact contact, pruning impossible threshold paths.
    c=law[0][2]
    todo=deque([("",F(0),F(0),F(0),F(1))])
    while todo:
        word,u,v,low,high=todo.popleft()
        if len(word)>=15:
            continue
        for side,r,s in (('1',u/c,(v+1)/c),('2',(1-u)/(1-c),(-1-v)/(1-c))):
            # 0 <= r+s*t <= 1-t
            lo,hi=low,high
            for coefficient,rhs in ((-s,r),(s+1,1-r)):
                if coefficient>0:
                    hi=min(hi,rhs/coefficient)
                elif coefficient<0:
                    lo=max(lo,rhs/coefficient)
                elif rhs<0:
                    hi=F(-1)
            if hi<lo:
                continue
            if s!=-1 and lo<=(1-r)/(s+1)<=hi:
                try:
                    return _pil_case_chain(law,word+side)
                except ValueError:
                    pass
            todo.append((word+side,r,s,lo,hi))
    raise ValueError("No exact PIL contact found. Do not substitute a finite-horizon search.")


ALL_RULE="Use all_policy_orders[i] at integer stock i in the stated table, otherwise order zero"
PIL_RULE="q=max(0,U-sum_d P(d)*max(i-d,0)), after receipt and before current demand"


def solve(data):
    """Find and verify both infinite-horizon optima, in rational arithmetic."""
    law=_law(data)
    for m in (5,8,12,20):
        try:
            policy,proof=_all_proposal(law,m)
            g=_all_check(law,policy,proof)
            break
        except ValueError:
            continue
    else:
        raise ValueError("Could not certify a full-policy optimum")
    U,C,cert=_pil_search(law)
    variables=dict(all_policy_orders=policy,all_policy_rule=ALL_RULE,
                   pil_target=str(U),pil_rule=PIL_RULE)
    pil=dict(target=str(U),value=str(C),full_gap=str(C-g),proof=cert)
    verify(data,variables,proof,pil)
    return dict(value=str(g),variables=variables,proof=proof,pil=pil)


def verify(data,variables,proof,pil):
    """Validate the full policy and optimal fixed PIL target against all real choices."""
    law=_law(data)
    require(variables.get('all_policy_rule')==ALL_RULE and variables.get('pil_rule')==PIL_RULE,
            "Unrecognized control rule")
    require(set(variables)=={'all_policy_orders','all_policy_rule','pil_target','pil_rule'},
            "Unexpected policy fields")
    g=_all_check(law,variables['all_policy_orders'],proof)
    pc=pil['proof']
    if pc['type']=="zero_shift":
        U,C,checked=_pil_case_zero(law)
    else:
        U,C,checked=_pil_case_chain(law,pc['word'])
    require(variables['pil_target']==str(U) and g<=C and pil==dict(
        target=str(U),value=str(C),full_gap=str(C-g),proof=checked),
        "Incorrect PIL decision or certificate")
    return True
