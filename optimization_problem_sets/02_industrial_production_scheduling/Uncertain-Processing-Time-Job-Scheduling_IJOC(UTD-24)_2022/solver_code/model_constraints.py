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
    I,J,T,O=[data[k] for k in ['I','J','T','Omega']];c=Checks(tolerance)
    def p(name,*indices):
        a=data[name]
        for k in indices:a=a[k] if k in a else a[str(k)]
        return float(a)
    def v(name,*indices):
        key=name+'_'+'_'.join(map(str,indices))
        if key not in values:raise ValueError('Missing candidate variable '+key)
        value=float(values[key])
        if not math.isfinite(value):raise ValueError('Non-finite candidate variable '+key)
        return value
    x=lambda i,j:v('x',i,j)
    z=lambda i,j,t,o:v('z',i,j,t,o)
    b=lambda o:v('beta',o)
    bi=lambda i,o:v('beta',i,o)
    for j in J:c.eq('M2',sum(x(i,j) for i in I),1,j)
    for i in I:
        for j in J:c.domain('M9',x(i,j),True,ub=1,label=(i,j))
    for o in O:
        c.domain('M11_beta',b(o),label=o)
        for i in I:
            c.domain('M11_beta_i',bi(i,o),label=(i,o));c.le('M3',bi(i,o),b(o),(i,o))
            for j in J:
                c.le('M4',sum((float(t)+p('p_ij^omega',i,j,o))*z(i,j,t,o) for t in T),b(o),(i,j,o))
                for t in T:
                    c.domain('M10',z(i,j,t,o),True,ub=1,label=(i,j,t,o));c.le('M5',z(i,j,t,o),x(i,j),(i,j,t,o))
                    if float(t)<p('r_j',j):c.eq('M8',z(i,j,t,o),0,(i,j,t,o))
            for t in T:
                used=sum(p('c_ij',i,j)*z(i,j,tp,o) for j in J for tp in T if float(tp)<=float(t)<float(tp)+p('p_ij^omega',i,j,o))
                c.le('M7',used,p('K_i',i),(i,t,o))
        for j in J:c.eq('M6',sum(z(i,j,t,o) for i in I for t in T),1,(j,o))
    obj=sum(p('pi_omega',o)*b(o) for o in O)
    if objective is not None:c.eq('M1_objective',obj,float(objective))
    result=c.result();result['objective_recomputed']=obj
    result['all_tex_groups']=['M2','M3','M4','M5','M6','M7','M8','M9','M10','M11_beta','M11_beta_i']
    result['vacuous_groups']=[g for g in result['all_tex_groups'] if g not in c.groups]
    return result
