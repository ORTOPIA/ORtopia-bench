import os, sys, time, json, base64, io
from pathlib import Path
start = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + max(0, seconds - 45)
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key] = '1'
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

source = Path(sys.argv[1])
spec = json.loads(source.read_text())
with np.load(source.parent / spec['data_file'], allow_pickle=False) as archive:
    data = dict(archive)
nb, ng, ne, nc = [spec[key] for key in ('buses','generators','branches','cases')]
bus = data['unit_bus']
ends = np.r_[data['f'],data['t']]
other = np.r_[data['t'],data['f']]
yser, tap = data['y'], data['tap']
diag = sp.diags
self_y = np.r_[(yser+1j*data['b_ch'][0])/abs(tap)**2,yser+1j*data['b_ch'][1]]
mutual = np.r_[-yser/tap.conj(),-yser/tap]

def select(indices,size):
    return sp.csr_matrix((np.ones(len(indices)),(np.arange(len(indices)),indices)),shape=(len(indices),size))

terminal = select(ends,nb)
current = diag(self_y)@terminal + diag(mutual)@select(other,nb)
gens = select(bus,nb).T.tocsr()
load = data['p_load']+1j*data['q_load']
positive = lambda values: np.maximum(0.,values)
flowprice = np.tile(data['flow_price'],2)
flowkink = np.tile(data['flow_kink'],2)
imbprice = np.r_[data['p_price'],data['q_price']]
imbkink = data['imb_kink'].ravel()

def generation_cost(pg):
    return data['gen_price']@pg + data['gen_increment']@positive(pg-data['gen_kink'])

class Network:
    def __init__(self,case,base):
        self.base = base
        self.case = case
        self.live = np.arange(ng)!=data['out_g'][case]
        self.pmax = data['pmax']*self.live
        self.low = gens@(data['qmin']*self.live)
        self.high = gens@(data['qmax']*self.live)
        self.lines = current.copy()
        lost = data['out_e'][case]
        if lost>=0:
            self.lines = diag(np.tile(np.arange(ne)!=lost,2).astype(float))@current
        self.ybus = terminal.T@self.lines
        self.limit = np.tile(data['rating']*(data['emergency'] if case else 1.),2)
        self.fixed = bus[self.live] if case else np.array([],int)

    def regulate(self, output):
        regulated = bus[self.live]
        error = output['q_imb'][regulated]
        self.at_max = regulated[error>1e-7]
        self.at_min = regulated[error< -1e-7]
        self.fixed = regulated[abs(error)<=1e-7]
        self.low[self.at_max] = self.high[self.at_max]
        self.high[self.at_min] = self.low[self.at_min]

    def evaluate(self,state):
        angle,vm,control = state
        voltage = vm*np.exp(1j*angle)
        amps = self.lines@voltage
        need = voltage*np.conj(self.ybus@voltage)+load
        if self.case:
            pg = np.clip(self.base['pg']+data['alpha']*control[0],0,self.pmax)
        else:
            pg = np.clip(control,0,self.pmax)
        shunt = np.clip((need.imag-self.high)/vm**2,0,data['shunt'])
        qg = np.clip(need.imag[bus]-shunt[bus]*vm[bus]**2,self.low[bus],self.high[bus])
        pm = need.real-gens@pg
        qm = need.imag-gens@qg-shunt*vm**2
        slack = positive(abs(amps)*np.maximum(1.,vm[ends])-self.limit)
        imbalance = abs(np.r_[pm,qm])
        penalty = imbprice@(imbalance+2*positive(imbalance-imbkink))+flowprice@(slack+2*positive(slack-flowkink))
        result = dict(pg=pg,qg=qg,frequency=control.copy() if self.case else np.zeros(1),vr=voltage.real,vi=voltage.imag,vm=vm,shunt=shunt,p_imb=pm,q_imb=qm,slackf=slack[:ne],slackt=slack[ne:])
        return penalty,result

    def step(self,state,radius,iteration):
        angle,vm,control = state
        voltage = vm*np.exp(1j*angle)
        amps = self.lines@voltage
        injection = voltage*np.conj(self.ybus@voltage)
        need = injection+load
        jac = diag(voltage)@self.ybus.conj()@diag(voltage.conj())
        derivative = sp.hstack([1j*(diag(injection)-jac),(diag(injection)+jac)@diag(1/vm)],format='csr')
        lower = np.maximum(data['vlo']-vm,-radius)
        upper = np.minimum(data['vhi']-vm,radius)
        lower[self.fixed] = upper[self.fixed] = 0
        if hasattr(self,'at_max'):
            upper[self.at_max] = np.minimum(upper[self.at_max],self.base['vm'][self.at_max]-vm[self.at_max])
            lower[self.at_min] = np.maximum(lower[self.at_min],self.base['vm'][self.at_min]-vm[self.at_min])
        if self.case:
            raw = self.base['pg']+data['alpha']*control[0]
            pg = np.clip(raw,0,self.pmax)
            slope = data['alpha']*self.live*(raw<self.pmax)*(raw>=0)
            pjac = -sp.csr_matrix((gens@slope)[:,None])
            ctrl_lo, ctrl_hi = [-spec['frequency_limit']-control[0]], [spec['frequency_limit']-control[0]]
        else:
            pg = control
            pjac = -gens
            ctrl_lo,ctrl_hi = -pg,self.pmax-pg
        width = 2*nb+len(control)
        variables = sp.eye(width,format='csr')
        jac_p = sp.hstack([derivative.real,pjac],format='csr')
        jac_q = sp.hstack([derivative.imag,sp.csr_matrix(pjac.shape)],format='csr')
        jac_cap = diag(2*vm*data['shunt'])@variables[nb:2*nb]
        mismatch = need.real-gens@pg
        rows = [jac_p,-jac_p,jac_q-jac_cap,-jac_q]
        bounds = [-mismatch,mismatch,self.high+data['shunt']*vm**2-need.imag,need.imag-self.low]
        active = np.where(abs(amps)*np.maximum(1.,vm[ends])>self.limit-(.18 if iteration<3 else min(.12,22*radius)))[0]
        if iteration==0 and not self.case:
            active = np.arange(2*ne)
        line_jac = self.lines[active]@diag(voltage)
        line_jac = sp.hstack([1j*line_jac,line_jac@diag(1/vm),sp.csr_matrix((len(active),len(control)))],format='csr')
        end_vm = vm[ends[active]]
        factor = np.maximum(1.,end_vm)
        amp = amps[active]
        directions = [0.]
        if iteration<2 and not self.case:
            directions = np.arange(8)*np.pi/4
        elif radius>.001:
            directions = [0.,.18,-.18]
        for offset in directions:
            unit = np.exp(-1j*(np.angle(amp)+offset))
            projection = (unit*amp).real
            rows.append((diag(unit*factor)@line_jac).real+diag(projection*(end_vm>1))@variables[nb+ends[active]])
            bounds.append(self.limit[active]-factor*projection)
        numflow = len(active)
        costs = np.r_[imbprice,flowprice[active]]
        kinks = np.r_[imbkink,flowkink[active]]
        indices = np.r_[np.arange(nb),np.arange(nb),nb+np.arange(nb),nb+np.arange(nb),2*nb+np.tile(np.arange(numflow),len(directions))]
        if not self.case:
            rows.append(variables[2*nb:])
            bounds.append(data['gen_kink']-pg)
            indices = np.r_[indices,len(costs)+np.arange(ng)]
        count = len(costs)+(0 if self.case else ng)
        slackmat = -select(indices,count)
        matrix = sp.hstack([sp.vstack(rows),slackmat,slackmat[:,:len(costs)]],format='csr')
        grad = np.zeros(width)
        if not self.case:
            grad[2*nb:] = data['gen_price']
        objective = np.r_[grad,costs,[] if self.case else data['gen_increment'],3*costs]
        trust = min(.32,5*radius)*np.ones(nb)
        trust[0] = 0
        lo = np.r_[-trust,lower,ctrl_lo,np.zeros(count+len(costs))]
        hi = np.r_[trust,upper,ctrl_hi,kinks,np.full(count,np.inf)]
        result = linprog(objective,matrix,np.concatenate(bounds),bounds=np.column_stack([lo,hi]),method='highs-ipm',options={'time_limit':max(.2,deadline-time.monotonic()),'ipm_optimality_tolerance':1e-9})
        if not result.success:
            return None
        return result.x[:nb],result.x[nb:2*nb],result.x[2*nb:width]

    def warm_start(self):
        base = self.base
        angle = np.arctan2(base['vi'],base['vr'])
        vm = base['vm'].copy()
        control = np.zeros(1)
        free = np.setdiff1d(np.arange(nb),self.fixed)
        shunt = base['shunt']
        best = self.evaluate((angle,vm.copy(),control))
        for iteration in range(9):
            if time.monotonic() >= deadline or best[0]<1e-8:
                break
            voltage = vm*np.exp(1j*angle)
            injection = voltage*np.conj(self.ybus@voltage)
            raw = base['pg']+data['alpha']*control[0]
            pg = np.clip(raw,0,self.pmax)
            slope = data['alpha']*self.live*(raw<self.pmax-1e-9)*(raw>=0)
            mismatch = injection+load-gens@pg-1j*shunt*vm**2
            rhs = -np.r_[mismatch.real,mismatch.imag[free]]
            if abs(rhs).max()<1e-11:
                break
            jac = diag(voltage)@self.ybus.conj()@diag(voltage.conj())
            phase = (1j*(diag(injection)-jac)).tocsr()[:,1:]
            mag = ((diag(injection)+jac)@diag(1/vm)-diag(2j*shunt*vm)).tocsr()[:,free]
            deriv = sp.hstack([phase,mag,sp.csr_matrix((-(gens@slope))[:,None])],format='csr')
            system = sp.vstack([deriv.real,deriv.imag[free]],format='csc')
            change = sp.linalg.spsolve(system,rhs)
            if not np.isfinite(change).all():
                break
            angle[1:] += change[:nb-1]
            vm[free] += change[nb-1:-1]
            control = np.clip(control+change[-1],-spec['frequency_limit'],spec['frequency_limit'])
            candidate = self.evaluate((angle,np.clip(vm,data['vlo'],data['vhi']),control))
            if candidate[0]<best[0]:
                best = candidate
        return best

    def optimize(self,initial=None):
        if initial is not None:
            state = (np.arctan2(initial['vi'],initial['vr']),initial['vm'],initial['frequency'])
        elif self.case:
            state = (np.arctan2(self.base['vi'],self.base['vr']),self.base['vm'],np.zeros(1))
        else:
            state = (np.zeros(nb),np.minimum(data['vhi'],np.full(nb,1.027)),self.pmax*.72)
        def score(candidate):
            cost, output = self.evaluate(candidate)
            return cost+(0 if self.case else generation_cost(output['pg']))
        best = score(state)
        radius = .009 if self.case else .085
        for iteration in range(14 if self.case else 28):
            if time.monotonic()>=deadline or best<1e-7:
                break
            delta = self.step(state,radius,iteration)
            if delta is None:
                break
            previous = best
            for fraction in (1.,.5,.25,.125,.0625,.03125):
                trial = tuple(value+fraction*change for value,change in zip(state,delta))
                angle,vm,control = trial
                vm = np.clip(vm,data['vlo'],data['vhi'])
                if self.case:
                    vm[self.fixed] = self.base['vm'][self.fixed]
                    if hasattr(self,'at_max'):
                        vm[self.at_max] = np.minimum(vm[self.at_max],self.base['vm'][self.at_max])
                        vm[self.at_min] = np.maximum(vm[self.at_min],self.base['vm'][self.at_min])
                    control = np.clip(control,-spec['frequency_limit'],spec['frequency_limit'])
                else:
                    control = np.clip(control,0,self.pmax)
                trial = angle,vm,control
                value = score(trial)
                if value < best:
                    best,state = value,trial
                    break
            if previous-best<1e-7 and radius<1e-5:
                break
            radius *= .23 if fraction<.5 else (.62 if iteration>=2 else .94)
        return self.evaluate(state)

outputs = []
penalties = []
for case in range(nc):
    network = Network(case,outputs[0] if case else None)
    penalty,output = network.warm_start() if case else network.optimize()
    outputs.append(output)
    penalties.append(penalty)
    if case%10==0 or case==nc-1:
        print(case,round(time.monotonic()-start,2),generation_cost(output['pg']),penalty,*(abs(output[name]).sum() for name in ('p_imb','q_imb','slackf','slackt')),flush=True)
print('Initial mean recourse',np.mean(penalties[1:]),flush=True)
warm = outputs.copy()
for case in sorted(range(1,nc),key=lambda index:-penalties[index]):
    if time.monotonic()>=deadline or penalties[case]<1e-7:
        break
    network = Network(case,outputs[0])
    penalty,output = network.optimize(outputs[case])
    if penalty<penalties[case]:
        penalties[case],outputs[case] = penalty,output
print('Fixed voltage mean recourse',np.mean(penalties[1:]),flush=True)
for initial_set in (outputs,warm):
    for case in sorted(range(1,nc),key=lambda index:-penalties[index]):
        if time.monotonic()>=deadline or penalties[case]<1e-7:
            break
        network = Network(case,outputs[0])
        initial = initial_set[case]
        network.regulate(initial)
        if not (network.at_min.size or network.at_max.size):
            continue
        penalty,output = network.optimize(initial)
        if penalty<penalties[case]:
            penalties[case],outputs[case] = penalty,output
    print('Regulated mean recourse',np.mean(penalties[1:]),flush=True)
arrays = {name:np.stack([output[name] for output in outputs]) for name in outputs[0]}
live = np.arange(ng)[None,:]!=data['out_g'][:,None]
expected = np.clip(arrays['pg'][0]+arrays['frequency']*data['alpha'],0,data['pmax']*live)
assert np.max(abs(arrays['pg']-expected))<1e-8
change = arrays['vm'][:,bus]-arrays['vm'][0,bus]
assert np.max(positive(change)*(arrays['qg']-data['qmin']*live))<1e-8
assert np.max(positive(-change)*(data['qmax']*live-arrays['qg']))<1e-8
assert all(np.isfinite(values).all() for values in arrays.values())
objective = generation_cost(arrays['pg'][0])+penalties[0]+np.mean(penalties[1:])
print('Estimated objective',objective,flush=True)
buffer = io.BytesIO()
np.savez_compressed(buffer,**arrays)
Path(sys.argv[2]).write_text(json.dumps({'npz_base64':base64.b64encode(buffer.getvalue()).decode()}))
