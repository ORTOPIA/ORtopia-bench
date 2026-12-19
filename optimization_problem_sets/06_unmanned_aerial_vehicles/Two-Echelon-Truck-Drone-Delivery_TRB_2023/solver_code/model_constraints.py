import math

class Checks:
    def __init__(self, tolerance=1e-5):
        self.tolerance=tolerance; self.groups={}; self.errors=[]
    def add(self, group, violation, label=''):
        violation=float(violation)
        if not math.isfinite(violation): violation=math.inf
        violation=max(0.0,violation)
        g=self.groups.setdefault(group,{'count':0,'maximum_violation':0.0})
        g['count']+=1; g['maximum_violation']=max(g['maximum_violation'],violation)
        if violation>self.tolerance and len(self.errors)<100:
            self.errors.append({'group':group,'index':str(label),'violation':violation})
    def eq(self, group, a,b=0,label=''):self.add(group,abs(a-b),label)
    def le(self, group, a,b=0,label=''):self.add(group,a-b,label)
    def domain(self, group, x, binary=False,lb=0,ub=math.inf,label=''):
        self.add(group,max(lb-x,x-ub,abs(x-round(x)) if binary and math.isfinite(x) else 0),label)
    def result(self):
        worst=max((x['maximum_violation'] for x in self.groups.values()),default=0)
        return {'passed':worst<=self.tolerance,'tolerance':self.tolerance,
                'maximum_violation':worst,'constraint_groups':self.groups,'errors':self.errors,
                'method':'Independent numerical evaluation of the current TeX equations and domains'}

def flat_value(values,name,*indices):
    key=name+'['+','.join(map(str,indices))+']'
    if key not in values:raise ValueError('Missing candidate variable '+key)
    value=float(values[key])
    if not math.isfinite(value):raise ValueError('Non-finite candidate variable '+key)
    return value

def check_solution(data, values, objective=None,tolerance=1e-5):
    d=dict(data);d.update(data.get('sets',{}));d.update(data.get('parameters',{}))
    V,Z,Zd,Kv,Kd=[list(d[k]) for k in ['V','Z','Z_d','K_v','K_d']]
    A=set(map(tuple,d['A']));c=Checks(tolerance)
    def p(name,*indices):
        obj=d[name]
        if not isinstance(obj,dict):return float(obj)
        flat=','.join(map(str,indices))
        if flat in obj:return float(obj[flat])
        for k in indices:obj=obj[k] if k in obj else obj[str(k)]
        return float(obj)
    x=lambda k,i,j:flat_value(values,'x',k,i,j) if (i,j) in A else 0.0
    y=lambda k,e:flat_value(values,'y',k,e)
    h=lambda k,i:flat_value(values,'h',k,i)
    u=lambda i,j:flat_value(values,'u',i,j) if j in Zd else 0.0
    z=lambda i,j:flat_value(values,'z',i,j)
    w=lambda k,i:flat_value(values,'omega',k,i)
    a=lambda i:flat_value(values,'a',i)
    phi=lambda i:flat_value(values,'phi',i)
    hs=lambda i:sum(h(k,i) for k in Kv)
    ys=lambda k:sum(y(k,e) for e in Kd)
    incoming=lambda k,i:sum(x(k,j,i) for j in V)
    for k in Kv:
        for i,j in A:c.domain('D_x',x(k,i,j),True,ub=1,label=(k,i,j))
        for e in Kd:c.domain('D_y',y(k,e),True,ub=1,label=(k,e))
        for i in Z:
            c.domain('D_h',h(k,i),True,ub=1,label=(k,i));c.domain('D_omega',w(k,i),label=(k,i))
    for i in Z:
        c.domain('D_phi',phi(i),label=i)
        for j in Zd:
            c.domain('D_u',u(i,j),True,ub=1,label=(i,j));c.domain('D_z',z(i,j),True,ub=1,label=(i,j))
    for i in V:c.domain('D_a',a(i),label=i)
    for j in Z:c.eq('C01',sum(incoming(k,j) for k in Kv)+sum(u(i,j) for i in Z),1,j)
    for k in Kv:
        c.le('C02',sum(x(k,0,j) for j in Z),1,k)
        for j in V:c.eq('C03',incoming(k,j),sum(x(k,j,i) for i in V),(k,j))
        c.le('C07',ys(k),p('Gamma'),k)
        for i in Z:
            c.le('C05',h(k,i),ys(k),(k,i));c.le('C06',h(k,i),incoming(k,i),(k,i))
            c.le('C14',sum(z(i,j) for j in Zd),ys(k)+p('M')*(1-h(k,i)),(k,i))
            c.le('C16',p('q',i)+sum(p('q',j)*u(i,j) for j in Zd)-w(k,i),p('M_j',i)*(1-incoming(k,i)),(k,i))
        c.le('C17',sum(w(k,j) for j in Z)+p('q_d')*ys(k),p('Q'),k)
    for e in Kd:c.le('C25',sum(y(k,e) for k in Kv),1,e)
    for i in Z:
        c.le('C15',sum(z(i,j) for j in Zd),1+p('M_prime')*hs(i),i)
        c.le('C18',p('t_v',0,i)-a(i),p('M_prime_j',i)*(1-sum(x(k,0,i) for k in Kv)),i)
        c.le('C22',p('s_v',i)*sum(incoming(k,i) for k in Kv),phi(i),i)
        for j in V:c.le('C19',a(i)+phi(i)+p('t_v',i,j)-a(j),p('M_ij',i,j)*(1-sum(x(k,i,j) for k in Kv)),(i,j))
        for j in Zd:
            c.le('C04',u(i,j),hs(i),(i,j));c.le('C08',u(i,j),p('E_ij',i,j),(i,j))
            if i not in Zd:c.le('C11',z(i,j),u(i,j),(i,j))
            c.le('C20',a(i)+p('t_0')+p('t_d',i,j)-a(j),p('M_prime_ij',i,j)*(2-z(i,j)-u(i,j)),(i,j))
            c.le('C23',a(j)+p('s_d',j)+p('t_d',j,i)-a(i)-phi(i),p('M_doubleprime_ij',i,j)*(1-u(i,j)),(i,j))
    for j in Zd:
        c.eq('C09',sum(u(i,j) for i in Z),sum(z(i,j) for i in Z),j)
        for i in Zd:
            c.le('C10',z(i,j)+hs(i),1+u(i,j),(i,j))
            c.le('C13',z(i,j),sum(u(l,i) for l in Z)+hs(i),(i,j))
            for l in Z:
                c.le('C12',u(l,i)-u(l,j),1+hs(i)-z(i,j),(l,i,j))
                c.le('C21',a(i)+p('s_d',i)+p('t_d',i,l)+p('t_0')+p('t_d',l,j)-a(j),p('M_ijl',i,j,l)*(2-z(i,j)-u(l,i)),(l,i,j))
    for i in V:c.le('C24',a(i),p('l',i),i)
    recomputed=sum(p('t_v',i,j)*x(k,i,j) for k in Kv for i,j in A)+sum(phi(i) for i in Z)
    if objective is not None:c.eq('objective',recomputed,float(objective))
    result=c.result();result['objective_recomputed']=recomputed
    result['all_tex_groups']=list('C%02d'%i for i in range(1,26))+['D_x','D_y','D_h','D_u','D_z','D_omega','D_a','D_phi']
    result['vacuous_groups']=[g for g in result['all_tex_groups'] if g not in c.groups]
    return result
