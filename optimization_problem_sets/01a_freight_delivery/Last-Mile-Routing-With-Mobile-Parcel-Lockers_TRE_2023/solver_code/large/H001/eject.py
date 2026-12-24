from schedule import pack, unpack, context, block, three, T, C, S, lo, hi

def descent(r,seed,steps):
    u=pack(r)
    data=context(*u,T,C,S,lo,hi)
    for i in range(steps):
        g,n=block(u[2],u[3],data,[2,4,3][i%3],seed+i)
        for j in range(12):
            x=three(u[2],u[3],data)
            if x<=1.e-7:break
            g+=x
        if g<1.e-7:break
    return unpack(*u)
