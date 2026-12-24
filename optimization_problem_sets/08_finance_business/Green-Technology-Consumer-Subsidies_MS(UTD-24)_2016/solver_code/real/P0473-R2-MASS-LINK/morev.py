def resp(r,row):
    c,b,m,a=row[-4:]
    lo=c;hi=min(32300,r+c+(m-a)/b)
    for _ in range(43):
        p=(lo+hi)*.5
        if m+b*r-2*b*(p-c)-a*(c/p)**2>0:lo=p
        else:hi=p
    p=(lo+hi)*.5;mu=m+b*(r+c-p)
    return p,mu+a-2*a*c/p,mu-a*(c/p)**2

