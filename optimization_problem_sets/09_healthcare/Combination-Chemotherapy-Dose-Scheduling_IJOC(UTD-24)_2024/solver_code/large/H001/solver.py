#!/usr/bin/env python3
"""Search schedule columns by exact simulation and allocate pooled stock."""
import os
import sys
import time
START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT']) if __name__ == '__main__' else 0
for _var in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'BLIS_NUM_THREADS'):
    os.environ[_var] = '1'
import base64
import io
import json
from fractions import Fraction
from pathlib import Path
import numpy as np


import ctypes
import mmap
import struct
import platform


class ScheduleKernel:
    """Optional AVX-512 implementation of the exact 4-slot recurrence.

    Code is generated from constants and fixed instructions, never from input bytes.
    NumPy is used on other platforms and for the independent export check.
    """
    def __init__(self, solver):
        if platform.machine() != 'x86_64' or sys.platform != 'linux':
            raise RuntimeError('non-SysV execution')
        from numpy._core._multiarray_umath import __cpu_features__
        if not __cpu_features__.get('AVX512F') or not __cpu_features__.get('AVX512VL'):
            raise RuntimeError('AVX512F/VL unavailable')
        self.days = solver.days
        weights = solver.temporal.ravel()
        constants = [solver.initial, solver.grid_floor, solver.turnover, 2., .5, 79., 1/1024., 1/640., 1/896.,
                     *solver.threshold, *solver.ret]
        self.constants = np.concatenate((np.array(constants),np.array([0x0000000300000003],dtype='u8').view('d'),weights))
        code = bytearray.fromhex('f3 0f 1e fa')
        
        def m(base, offset=0):
            return base,offset

        def ev(op, dst, src=0, arg=0, *, mp=1, pp=1, w=1, vl=2, bc=0, mask=0, zero=0, imm=None):
            r = dst
            if isinstance(arg,tuple):
                rm,disp = arg
                x,b = 0,(rm>>3)&1
                mod = 2
                tail = struct.pack('<i',disp)
            else:
                rm=arg
                x,b = (rm>>4)&1,(rm>>3)&1
                mod=3
                tail = b''
            first = (0xf0 ^ (((r&8)<<4)|(x<<6)|(b<<5)|(r&16))) | mp
            second = (w<<7)|((15^(src&15))<<3)|4|pp
            third = (zero<<7)|(vl<<5)|(bc<<4)|((1^((src>>4)&1))<<3)|mask
            code.extend((0x62,first,second,third,op,(mod<<6)|((dst&7)<<3)|(rm&7)))
            code.extend(tail)
            if imm is not None:
                code.append(imm)

        def binary(op, d, a, b):
            ev(op,d,a,b,bc=int(isinstance(b,tuple)))

        def const(ix):
            return m(9,ix*8)

        def raw(text):
            code.extend(bytes.fromhex(text))

        def jump_back(to):
            raw('0f 85')
            code.extend(struct.pack('<i',to-len(code)-4))

        raw('4d 85 c0 0f 84')
        done_patch = len(code)
        raw('00 00 00 00')
        block = len(code)
        for d in (0,1,2,5,6,7,31,*range(16,31)):
            binary(0x57,d,d,d)
        ev(0x19,3,0,const(0),mp=2,w=1)
        binary(0x58,4,3,31)
        ev(0x10,15,0,m(6))
        binary(0x5c,14,15,const(5))
        ev(0x58,12,0,const(15),mp=2,w=0,vl=1)
        raw('49 8d 81 80 00 00 00')
        raw('41 ba')
        code.extend(struct.pack('<i',self.days))
        day = len(code)
        ev(0x33,11,0,m(7),mp=2,w=0,vl=1)
        lag_two,lag_one=6,7
        for slot in range(4):
            for drug in range(3):
                binary(0x5c,10,drug,const(9+drug))
                binary(0x5f,10,10,31)
                for phase in range(5):
                    ev(0xb8,16+drug*5+phase,10,m(0,(5*slot+phase)*8),mp=2,bc=1)
            binary(0x59,9,3,const(4))
            binary(0x58,9,9,const(4))
            ev(0x09,9,0,9,mp=3,imm=1)
            binary(0x59,9,9,const(3))
            ev(0xc2,1,9,const(1),bc=1,imm=30)
            ev(0x59,9,9,lag_two,mask=1,zero=1)
            ev(0x19,10,0,const(0),mp=2,w=1)
            binary(0x5c,10,10,3)
            binary(0x59,10,10,const(2))
            binary(0x58,3,3,10)
            binary(0x5c,3,3,9)
            binary(0x5d,4,4,3)
            binary(0x5c,10,15,3)
            binary(0x5f,10,10,31)
            binary(0x58,5,5,10)
            binary(0x59,lag_two,0,const(6))
            binary(0x59,10,1,const(7))
            binary(0x58,lag_two,lag_two,10)
            binary(0x59,10,2,const(8))
            binary(0x58,lag_two,lag_two,10)
            binary(0x59,lag_two,lag_two,14)
            lag_two,lag_one=lag_one,lag_two
            for drug in range(3):
                binary(0x59,drug,drug,const(12+drug))
                if slot%2 and drug!=1:
                    continue
                shift = [slot,8+2*slot,4+slot][drug]
                if shift:
                    ev(0x72,2,13,11,w=0,vl=1,imm=shift)
                    inp=13
                else:
                    inp=11
                ev(0xdb,13,12,inp,w=0,vl=1)
                ev(0xe6,13,0,13,pp=2,w=0)
                binary(0x58,drug,drug,13)
        raw('48 83 c7 10 48 05 a0 00 00 00 41 ff ca')
        jump_back(day)
        for pos in range(15):
            ev(0x11,16+pos,0,m(2,pos*64))
        ev(0x11,4,0,m(1,0))
        ev(0x11,5,0,m(1,64))
        raw('48 81 c2 c0 03 00 00 48 81 c1 80 00 00 00 48 83 c6 40 49 ff c8')
        jump_back(block)
        code[done_patch:done_patch+4] = struct.pack('<i',len(code)-done_patch-4)
        raw('c5 f8 77 c3')
        self.jit = mmap.mmap(-1,len(code),prot=mmap.PROT_READ|mmap.PROT_WRITE|mmap.PROT_EXEC)
        self.jit.write(code)
        self.fn = ctypes.CFUNCTYPE(None,*([ctypes.c_void_p]*6))(ctypes.addressof(ctypes.c_char.from_buffer(self.jit)))

    def __call__(self, plans, susc):
        n = len(plans)
        blocks = (n+7)//8
        pp = np.empty((blocks*8,self.days),dtype=np.uint16)
        pp[:n] = plans
        pp[n:] = 0
        pp = np.ascontiguousarray(pp.reshape(blocks,8,self.days).transpose(0,2,1))
        bound = np.empty(blocks*8,dtype='d')
        bound[:n] = 80+susc
        bound[n:] = 80
        result = np.empty((blocks,15,8),dtype='d')
        health = np.empty((blocks,2,8),dtype='d')
        self.fn(pp.ctypes.data,bound.ctypes.data,result.ctypes.data,health.ctypes.data,blocks,self.constants.ctypes.data)
        return result.transpose(0,2,1).reshape(-1,15)[:n].astype('f'),health[:,0].reshape(-1)[:n],health[:,1].reshape(-1)[:n]


def real(value):
    return float(Fraction(value))


class Solver:
    def __init__(self, ipath, output):
        self.instance = instance = json.loads(ipath.read_text())
        with np.load(ipath.with_name('data.npz'), allow_pickle=False) as data:
            self.p0 = data['P0'].astype(np.float64)
            self.pinf = data['Pinf'].astype(np.float64)
            self.eta = data['eta'].astype(np.float64)
            self.limit = data['surgery_quarters'][:,None,None]/4.0 + data['share']
            self.susc = data['susceptibility']
        self.n = n = instance['patients']
        self.days = days = instance['days']
        self.steps = steps = instance['steps']
        self.budget = n*instance['stock_units_per_patient']
        self.stock = np.array(instance['dose_resource_weights'], np.int16)
        self.prob = np.array(instance['probability_weights'],np.int16)
        self.required = instance['required_probability_mass']
        form = instance['formal_parameters']
        self.rates = np.array(form['rates'])
        self.daily = np.array(form['daily_limits'])
        self.ret = np.array([real(item) for item in form['concentration_retention']])
        self.threshold = np.array([real(item) for item in form['effect_threshold']])
        self.caps = np.array(form['caps'])
        self.grid_floor = form['grid_floor']
        self.grid_width = form['grid_width']
        self.delay = form['delayed_slots']
        self.initial = form['initial_W']
        self.turnover = real(form['W_turnover'])
        self.divisor = np.array([1024.,640.,896.])
        self.tumor_ret = real(form['tumor_retention'])
        self.response = form['response_denominator']
        self.limit_deficit = (self.pinf+(self.p0-self.pinf)*self.tumor_ret**steps-self.limit).astype('f')
        k,q,j = np.indices((6,3,3))
        phase = (k+2*q+3*j)%5
        self.gain = (self.eta/self.response).astype('f')
        self.base_sum = float((self.pinf+(self.p0-self.pinf)*self.tumor_ret**steps)[:,0,:].sum())
        self.temporal = (self.tumor_ret ** (steps-1-np.arange(steps)[:,None])) * ((126-np.arange(5)[None,:])/128.)**np.arange(steps)[:,None]
        self.temporalf = self.temporal.astype('f')
        self.phasemap = np.concatenate([phase[:,:,j].ravel()+j*5 for j in range(3)])
        self.coeff = np.zeros((n,6,3,15), dtype='f')
        for drug in range(3):
            self.coeff[:,k[:,:,drug],q[:,:,drug],drug*5+phase[:,:,drug]] = self.gain[:,:,:,drug]
        self.nominal = self.coeff[:,0].sum(axis=1)
        self.rng = np.random.default_rng(instance['seed']+73)
        self.ids = np.arange(n)
        self.output = str(output)
        oral = np.array([a+4*b for a in range(3) for b in range(3) if a+b<=3], np.uint16)
        iv = np.array([a+4*b+16*c+64*d for a in range(4) for b in range(4-a) for c in range(4-a-b) for d in range(4-a-b-c)],np.uint16)
        self.actions = [oral,iv,oral]
        self.popcount = np.zeros(256,dtype=np.int16)
        for shift in range(0,8,2):
            self.popcount += (np.arange(256) >> shift)&3
        self.action_count = [self.popcount[x] for x in self.actions]
        self.bycount = [[act[self.popcount[act]==i] for i in range(4)] for act in self.actions]
        self.bycount_grid = np.zeros((3,4,60),dtype=np.uint16)
        for drug in range(3):
            for count,arr in enumerate(self.bycount[drug]):
                self.bycount_grid[drug,count,:] = np.resize(arr,60)
        self.maxstock = int(days*(self.daily[0]*self.stock[0]+self.daily[2]*self.stock[2])+((days+2)//3)*self.daily[1]*self.stock[1])
        self.vals = np.full((n,self.maxstock+1), -np.inf, dtype='f')
        self.plans = np.zeros((n,self.maxstock+1,days), dtype=np.uint16)
        self.rough_val = np.full(n,-np.inf,dtype='f')
        self.rough_schedule = np.zeros((n,days),dtype=np.uint16)
        self.best_out = np.inf
        self.last_price = 0.05
        self.unpacked = np.empty((3,4,256), np.float64)
        for drug in range(3):
            for slot in range(4):
                shift = (2*slot if drug==1 else slot)
                self.unpacked[drug,slot] = (np.arange(256)>>shift)&3 if drug==1 or slot%2==0 else 0
        self.kernel = None
        if (os.environ.get('SCHEDULE_NUMPY_ONLY')!='1' and steps==4*days and self.delay==2 and
                self.grid_width==2 and self.grid_floor==80 and self.initial==100):
            try:
                kernel = ScheduleKernel(self)
                if np.allclose(kernel(np.zeros((8,days),dtype=np.uint16),0)[1],100):
                    self.kernel = kernel
            except (OSError, RuntimeError, ImportError):
                pass
        self.time_end = START + max(1, SECONDS - min(14,max(3,SECONDS*.035)))

    def log(self, *msg):
        print(f'{time.monotonic()-START:7.1f}s', *msg, flush=True)

    def unpack(self, plans):
        first = plans&15
        third = (plans>>4)&15
        second = plans>>8
        return first,second,third

    def pack(self, drugs):
        return drugs[0] | (drugs[2]<<4) | (drugs[1]<<8)

    def resource(self, plans):
        return sum(weight*self.popcount[drug].sum(axis=-1,dtype=np.int16) for weight,drug in zip(self.stock,self.unpack(plans)))

    def simulate(self, plans, susc, strict=False):
        if self.kernel is not None and not strict:
            return self.kernel(plans,susc)
        count = len(plans)
        doses = np.ascontiguousarray(plans.T)
        concentrations = np.zeros((3,count),np.float64)
        effect = np.empty((3,count,self.steps),dtype='d' if strict else 'f')
        delay = np.zeros((self.delay+1,count),np.float64)
        w = np.full(count,self.initial,dtype=np.float64)
        worst = w.copy()
        total = np.zeros(count)
        tox_scale = 1.+susc
        cap_ok = np.ones(count, dtype=bool) if strict else None
        tox_ring = 0
        tox_del = 1
        for daycode in doses:
            codes = self.unpack(daycode)
            for slot in range(4):
                step = tox_ring
                for drug in range(3):
                    c = concentrations[drug]
                    np.maximum(c-self.threshold[drug],0.,out=effect[drug,:,step])
                delay[step % (self.delay+1)] = (concentrations[0]/1024+concentrations[1]/640+concentrations[2]/896)*tox_scale
                grid = np.floor(w*.5+.5)*2.
                grid[grid<=80.] = 0.
                w += (self.initial-w)*self.turnover-grid*delay[tox_del]
                tox_del += 1
                if tox_del > self.delay:
                    tox_del = 0
                np.minimum(worst,w,out=worst)
                if not strict:
                    total += np.maximum(80.+susc-w,0.)
                for drug in range(3):
                    concentrations[drug] *= self.ret[drug]
                    if slot%2==0 or drug==1:
                        concentrations[drug] += self.unpacked[drug,slot,codes[drug]]
                    if strict:
                        cap_ok &= concentrations[drug]<=self.caps[drug]+1.e-11
                tox_ring += 1
        feat = np.matmul(effect, self.temporal if strict else self.temporalf).transpose(1,0,2).reshape(count,15)
        if strict:
            return feat, worst, cap_ok
        return feat, worst, total

    def proc(self, plans, ids=None):
        if ids is None:
            ids = self.ids
        feat, worst, area = self.simulate(plans,self.susc[ids])
        healthy = worst-(80+self.susc[ids])
        gain = (feat[:,self.phasemap].reshape(-1,3,6,3).transpose(0,2,3,1)*self.gain[ids]).sum(axis=3)
        benefit = gain[:,0].sum(axis=1)
        deficit = (self.limit_deficit[ids]-gain).max(axis=2)
        order = np.argsort(deficit,axis=1)
        pos = (np.cumsum(self.prob[order],axis=1)<self.required).sum(axis=1)
        violation = deficit[np.arange(len(ids)),order[np.arange(len(ids)),pos]]
        return benefit, healthy, area, violation

    def construct(self, susc, count, distribution=None, suggestions=36):
        rng = self.rng
        if distribution is None:
            preference = rng.uniform(.45,1.65,(3,count))
            price = rng.uniform(0.0,0.9,count)
            decay = rng.uniform(.0,.043,(3,count))
        else:
            preference,price,decay = distribution
        floor = 80+susc
        weight = 1+susc
        doses = np.zeros((self.days,count), np.uint16)
        last = np.full(count,-3)
        concentration = np.zeros((3,count),np.float64)
        delayed = np.zeros((2,count),np.float64)
        health = np.full(count,self.initial,dtype=np.float64)
        index = np.arange(count)
        style = rng.uniform(0.15,1.3,(3,count))
        temp = rng.uniform(.10,1.2,count)
        statiness = rng.uniform(0.0,2., count)
        retard = rng.uniform(-1.,2.0,count)
        multiplier = rng.uniform(.05,.65,count)
        run_size = min(10,self.steps)
        for day in range(self.days):
            oral_left = self.actions[0][rng.integers(8,size=(suggestions,count))]
            oral_right = self.actions[2][rng.integers(8,size=(suggestions,count))]
            iv = self.actions[1][rng.integers(len(self.actions[1]),size=(suggestions,count))]
            iv[rng.random((suggestions,count))<.54]=0
            iv[:,day-last<3] = 0
            oral_left[0] = oral_right[0] = iv[0] = 0
            oral_right[1:4] = iv[1:4] = 0
            oral_left[4:7] = iv[4:7] = 0
            iv[7:12] = 0
            options = [oral_left,iv,oral_right]
            fit = np.zeros((suggestions,count))
            for drug in range(3):
                fit += ((self.popcount[options[drug]]*(preference[drug]*np.exp(-decay[drug]*(day*4))-price*self.stock[drug]))
                        + style[drug]*(self.popcount[options[drug]]>=2)*.15)
            fit += rng.gumbel(size=fit.shape)*temp
            # Carry the chosen prefix forward, validating the short zero-dose continuation.
            conc = [concentration[j] for j in range(3)]
            lag_two,lag_one = delayed
            w = health.copy()
            worst = w.copy()
            bad = np.zeros((suggestions,count),dtype=bool)
            for slot in range(min(run_size,self.steps-day*4)):
                grid = np.floor(w*.5+.5)*2.
                grid[grid<=80.] = 0.
                w = w+(self.initial-w)*self.turnover-grid*lag_two
                worst = np.minimum(w,worst)
                lag_two,lag_one = lag_one, (conc[0]/1024+conc[1]/640+conc[2]/896)*weight
                for drug in range(3):
                    conc[drug] = self.ret[drug]*conc[drug]
                    if slot<4 and (slot%2==0 or drug==1):
                        conc[drug] = conc[drug]+self.unpacked[drug,slot,options[drug]]
                        bad |= conc[drug]>self.caps[drug]
                if slot==3:
                    day_conc = conc.copy()
                    day_del = (lag_two,lag_one)
                    day_w = w
            bad |= worst<floor+1.e-6
            fit += multiplier*(np.minimum(day_w-82,12)*statiness*.15+retard*(np.maximum(health-day_w,0)*.70))
            fit[bad] = -np.inf
            pick = fit.argmax(axis=0)
            doses[day] = self.pack([option[pick,index] for option in options])
            last = np.where(iv[pick,index]>0,day,last)
            concentration = np.array([arr[pick,index] for arr in day_conc])
            delayed = np.array([arr[pick,index] for arr in day_del])
            health = day_w[pick,index]
        return np.ascontiguousarray(doses.T)

    def pool(self, repetition=1, size=640):
        for _ in range(repetition):
            for susc in (0,1):
                plans = self.construct(susc,size)
                self.add_pool(plans,susc)

    def add_pool(self, plans, susc):
        features, worst, _ = self.simulate(plans,susc)
        valid = (worst>=80+susc+1.e-7)
        plans,features = plans[valid],features[valid]
        if not len(plans):
            return
        ids = np.flatnonzero(self.susc==susc)
        stock = self.resource(plans)
        sorting = np.argsort(stock,kind='stable')
        plans,features,stock = plans[sorting],features[sorting],stock[sorting]
        group_start = np.r_[0,np.flatnonzero(np.diff(stock))+1]
        group_price = stock[group_start]
        for first in range(0,len(ids),192):
            group = ids[first:first+192]
            gain = (self.coeff[group].reshape(-1,15)@features.T).reshape(len(group),6,3,-1)
            benefit = gain[:,0].sum(axis=1)
            deficit = (self.limit_deficit[group,:,:,None]-gain).max(axis=2)
            feasible = np.einsum('ijk,j->ik',deficit< -3.e-6,self.prob)>=self.required
            exact = np.where(feasible,benefit,-np.inf)
            best = np.maximum.reduceat(exact,group_start,axis=1)
            improve = best>self.vals[group[:,None],group_price]
            i,ix = np.where(improve)
            if len(i):
                eq = exact == np.repeat(best,np.diff(np.r_[group_start,len(stock)]),axis=1)
                source = np.minimum.reduceat(np.where(eq,np.arange(len(stock)),len(stock)),group_start,axis=1)
                self.vals[group[i],group_price[ix]] = best[i,ix]
                self.plans[group[i],group_price[ix]] = plans[source[i,ix]]
            missing = ~np.isfinite(self.vals[group].max(axis=1))
            if missing.any():
                did = deficit[missing]
                order = did.argsort(axis=1)
                j = (np.cumsum(self.prob[order],axis=1)<self.required).sum(axis=1)
                margin = -np.take_along_axis(np.take_along_axis(did,order,axis=1),j[:,None,:],axis=1)[:,0]
                rank = margin - .002*stock
                best = rank.argmax(axis=1)
                missing_ids = group[missing]
                best_val = rank[np.arange(len(best)),best]
                imp = best_val>self.rough_val[missing_ids]
                self.rough_val[missing_ids[imp]]=best_val[imp]
                self.rough_schedule[missing_ids[imp]]=plans[best[imp]]

    def archive(self, plans, ids, stock, benefit, healthy, violation):
        valid = (healthy>=1.e-7)&(violation<=-3.e-6)&(benefit>self.vals[ids,stock]+1.e-7)
        ii = np.flatnonzero(valid)
        self.vals[ids[ii],stock[ii]]=benefit[ii]
        self.plans[ids[ii],stock[ii]]=plans[ii]

    def allocate(self):
        existing = np.isfinite(self.vals)
        if not existing.any(axis=1).all():
            self.log('missing',int((~existing.any(axis=1)).sum()),'chance-feasible schedules')
            return
        cheapest = existing.argmax(axis=1)
        if cheapest.sum()>self.budget:
            self.log('minimum stock',int(cheapest.sum()),'above budget',self.budget)
            return
        stock = np.arange(self.maxstock+1,dtype='f')
        low,high = 0.,1.
        best = self.vals.argmax(axis=1)
        chosen = cheapest
        if best.sum()<=self.budget:
            chosen = best
            high = 0.
        else:
            for _ in range(23):
                price = (low+high)*.5
                best = (self.vals-price*stock).argmax(axis=1)
                if best.sum()>self.budget:
                    low=price
                else:
                    high=price
                    chosen=best
            spare = self.budget-chosen.sum()
            if spare>0:
                diff = stock[None,:]-chosen[:,None]
                with np.errstate(divide='ignore',invalid='ignore'):
                    ratios = (self.vals-self.vals[self.ids,chosen,None])/diff
                ratios[(diff<=0)|(diff>spare)] = -np.inf
                target = ratios.argmax(axis=1)
                strength = ratios[self.ids,target]
                for idx in np.argsort(-strength):
                    if strength[idx]<=0 or not spare:
                        break
                    need = int(target[idx]-chosen[idx])
                    if need<=spare:
                        chosen[idx]=target[idx]
                        spare-=need
        self.last_price = high
        estimate = self.base_sum - self.vals[self.ids,chosen].astype('d').sum()
        if estimate < self.best_out-1.e-4:
            plans = self.plans[self.ids,chosen]
            objective = self.export(plans)
            if objective is not None:
                self.best_out = objective
                self.log('incumbent',f'{objective:.7f}','stock',int(chosen.sum()),'price',f'{high:.6f}')
        return chosen

    def export(self, plans):
        course = np.zeros((self.n,self.steps,3),dtype=np.int32)
        for slot in range(4):
            for drug,codes in enumerate(self.unpack(plans)):
                course[:,slot::4,drug] = self.unpacked[drug,slot,codes]
        if not ((course>=0)&(course<=self.rates)).all():
            raise ValueError('dose outside slot limits')
        oral = course[:,1::2,::2]
        daily = course.reshape(self.n,self.days,4,3).sum(axis=2)
        iv = daily[:,:,1]>0
        if oral.any() or (daily>self.daily).any() or (iv[:,:-2].astype(int)+iv[:,1:-1]+iv[:,2:]>1).any():
            raise ValueError('invalid local administration')
        if int((daily*self.stock).sum())>self.budget:
            raise ValueError('pooled limit violated')
        concentration = np.zeros((self.n,3),np.float64)
        ring = np.zeros((self.delay+1,self.n),np.float64)
        white = np.full(self.n,self.initial,dtype='d')
        min_white = white.copy()
        tumor = self.p0.copy()
        phase = np.indices((6,3,3))
        resistance = (126-(phase[0]+2*phase[1]+3*phase[2])%5)/128.
        for step in range(self.steps):
            ee = np.maximum(concentration-self.threshold,0.)
            tumor = self.pinf + (tumor-self.pinf)*self.tumor_ret - np.einsum('ikqj,ij->ikq',self.eta*resistance**step,ee)/self.response
            ring[step%(self.delay+1)] = np.sum(concentration/self.divisor,axis=1)*(1+self.susc)
            grid = np.floor(white/self.grid_width+0.5)*self.grid_width
            tox = np.where(grid==self.grid_floor,0.,grid*ring[(step-self.delay)%(self.delay+1)]) if step>=self.delay else 0.
            white = white+(self.initial-white)*self.turnover-tox
            np.minimum(min_white,white,out=min_white)
            concentration = concentration*self.ret+course[:,step]
            if (concentration>self.caps+1.e-9).any() or (white>self.initial+1.e-9).any():
                raise ValueError('trajectory above bounds')
        chance = ((tumor<=self.limit+1.e-10).all(axis=2)*self.prob).sum(axis=1)
        valid = (min_white>=80+self.susc-1.e-10)&(chance>=self.required)
        if not valid.all():
            self.log('independent validation rejected',int((~valid).sum()))
            return None
        objective = float(tumor[:,0].sum())
        if objective>=self.best_out:
            return None
        _,ix,assign = np.unique(plans,axis=0,return_index=True,return_inverse=True)
        stream = io.BytesIO()
        np.savez_compressed(stream,treatment=course[ix],assignment=assign.astype(np.int32))
        document = {'npz_base64':base64.b64encode(stream.getvalue()).decode(),'objective':objective}
        temp = self.output+'.partial'
        with open(temp,'w') as file:
            json.dump(document,file,separators=(',',':'))
        os.replace(temp,self.output)
        return objective

    def random_code(self, drug, quantity):
        return self.bycount_grid[drug,quantity,self.rng.integers(60,size=len(drug))]

    def mutate(self, plans, ids, donor, mode, temperature):
        rng = self.rng
        size = len(ids)
        row = np.arange(size)
        result = plans.copy()
        roll = rng.random(size)
        first = rng.integers(self.days,size=size)
        second = np.clip(first+rng.integers(-6,7,size=size),0,self.days-1)
        far = rng.random(size)<.20
        second[far] = rng.integers(self.days,size=far.sum())
        second = np.where(second==first,(first+1)%self.days,second)
        drug = rng.choice(3,size=size,p=[.37,.27,.36])
        shifts = np.array([0,8,4],np.int16)
        masks = np.array([15,255,15], np.uint16)
        shift = shifts[drug]
        mask = masks[drug]
        a = (plans[row,first]>>shift.astype('H')) & mask
        b = (plans[row,second]>>shift.astype('H')) & mask
        ac,bc = self.popcount[a],self.popcount[b]
        new_a = a.copy()
        new_b = b.copy()
        # Repack a day, alter one dose, or move dose between days.
        replace = roll<.47
        delta_prob = rng.random(size)
        delta = np.where(delta_prob<.33,-1,np.where(delta_prob<.66,1,0))
        quantity = np.clip(ac+delta,0,3)
        reselect = replace & (rng.random(size)<.17)
        quantity[reselect] = rng.integers(4,size=reselect.sum())
        code_a = self.random_code(drug,quantity)
        new_a[replace] = code_a[replace]
        shift_only = (roll>=.47)&(roll<.66)
        transfer = np.minimum(ac, np.minimum(3-bc, np.where(rng.random(size)<.78,1,3)))
        code_a = self.random_code(drug,ac-transfer)
        code_b = self.random_code(drug,bc+transfer)
        new_a[shift_only] = code_a[shift_only]
        new_b[shift_only] = code_b[shift_only]
        swap = (roll>=.66)&(roll<.76)
        new_a[swap],new_b[swap]=b[swap],a[swap]
        shifted_mask = mask<<shift.astype('H')
        result[row,first] = (result[row,first]&~shifted_mask)|(new_a<<shift.astype('H'))
        result[row,second] = (result[row,second]&~shifted_mask)|(new_b<<shift.astype('H'))
        # Exchange the oral agents on a day, occasionally with a neighboring day.
        exchange = (roll>=.76)&(roll<.89)
        rr = row[exchange]
        day = first[exchange]
        val = result[rr,day]
        result[rr,day] = (val&65280)|((val&15)<<4)|((val>>4)&15)
        exchange &= (rng.random(size)<.42)
        rr = row[exchange]
        da,db = first[exchange],second[exchange]
        val1,val2 = result[rr,da].copy(),result[rr,db].copy()
        if rng.random()<.5:
            result[rr,da] = (val1&65520)|(val2&15)
            result[rr,db] = (val2&65520)|(val1&15)
        else:
            result[rr,da] = (val1&65295)|(val2&240)
            result[rr,db] = (val2&65295)|(val1&240)
        # Replace a short block with another known schedule, or move a block in time.
        cross = roll>=.89
        if np.any(cross):
            rr = row[cross]
            day = first[cross]
            ends = np.minimum(day+rng.choice([1,2,3,4,6,9],size=len(rr)),self.days)
            slots = np.arange(self.days)[None,:]
            interval = (slots>=day[:,None])&(slots<ends[:,None])
            other = donor[rr].copy()
            shifted = rng.random(len(rr))<.32
            if shifted.any():
                srcslots = slots+rng.choice([-4,-3,-2,-1,1,2,3,4],size=(shifted.sum(),1))
                other[shifted] = np.where((srcslots>=0)&(srcslots<self.days),np.take_along_axis(plans[rr[shifted]],np.clip(srcslots,0,self.days-1),axis=1),0)
            result[rr] = np.where(interval,other,result[rr])
        # Keep newly added infusions in preference to old conflicting infusions.
        for at in (second,first):
            addition = (drug==1)&((result[row,at]>>8)>0)&((result[row,at]>>8)!=(plans[row,at]>>8))&~cross
            ri = row[addition]
            da = at[addition]
            for offset in (-2,-1,1,2):
                ix = da+offset
                good = (ix>=0)&(ix<self.days)
                result[ri[good],ix[good]] &= 255
        if np.any(cross):
            for day in range(self.days-1):
                rr = row[cross & (result[:,day]>255)]
                result[rr,day+1:day+3] &= 255
        return result

    def cheap_choices(self, price, ids):
        possible = self.vals[ids]
        return (possible-price*np.arange(self.maxstock+1,dtype='f')).argmax(axis=-1)

    def optimize_epoch(self, epoch, chosen):
        rng = self.rng
        ids = self.ids
        have = np.isfinite(self.vals.max(axis=1))
        if not have.all():
            ids = ids[~have]
            if len(ids)<64:
                ids = np.resize(ids,64)
        if have.all() and hasattr(self,'priority') and epoch>1 and epoch%4!=1:
            merit = (self.priority + rng.exponential(.010 if epoch%4!=3 else .003,self.n))
            keep = 2300 if epoch%4==2 else 1750
            ids = np.sort(np.argpartition(merit,-keep)[-keep:])
        number = len(ids)
        base_price = self.last_price or .065
        prices = rng.normal(base_price, [.013,.024,.008,.038,.004][epoch%5],size=(number,1)).astype('f')
        if epoch%9==6:
            prices = rng.uniform(.0,.16,(number,1)).astype('f')
        prices = np.clip(prices,0.,.29)
        desired = self.cheap_choices(prices,ids)
        schedule = np.where(have[ids,None],self.plans[ids,desired],self.rough_schedule[ids])
        if chosen is not None and epoch%3==1:
            paired = rng.random(number)<.45
            schedule[paired]=self.plans[ids[paired],chosen[ids[paired]]]
            prices[paired]=base_price
        strategies = [
            (.055,.0040,190,.16,5.5),
            (.037,.0018,240,.26,10.),
            (.026,.0012,170,.32,11.),
            (.085,.0060,300,.13,5.),
            (.015,.0007,210,.5,18.)]
        initial_temp,min_temp,iters,w_pen,terminal_pen = strategies[epoch%len(strategies)]
        if not have.all():
            prices[:] = .015
            terminal_pen = 25.
        if epoch<2 and have.all():
            iters = 135
        rates = rng.uniform(.65,1.5,number)
        cost = self.resource(schedule)
        primals = self.proc(schedule, ids)
        crowd = self.plans[ids,self.cheap_choices(rng.uniform(max(0.,base_price-.06),base_price+.075,(number,1)),ids)]
        w_slope = (1+self.susc[ids]) * 0.1 + w_pen
        for iteration in range(iters):
            if iteration%12==0 and time.monotonic()>self.time_end:
                break
            temp = (initial_temp*(min_temp/initial_temp)**(iteration/max(1,iters-1)))*rates
            if iteration%36==35:
                crowd = self.plans[ids,self.cheap_choices(rng.uniform(max(0.,base_price-.055),base_price+.065,(number,1)),ids)]
            if epoch>=2 and (iteration%5==0 or (epoch%7==4 and iteration%2==0)):
                donor = self.priority_plan[ids] if hasattr(self,'priority_plan') and iteration%2==0 else crowd
                candidate = self.coordinated(schedule,donor,epoch%5)
            else:
                candidate = self.mutate(schedule,ids,crowd,epoch%5,temp)
            changed = (candidate!=schedule).any(axis=1)
            cc = np.where(changed)[0]
            next_cost = self.resource(candidate[cc])
            next_primals = self.proc(candidate[cc],ids[cc])
            self.archive(candidate[cc],ids[cc],next_cost,next_primals[0],next_primals[1],next_primals[3])
            old_ben,old_health,old_area,old_def = (x[cc] for x in primals)
            new_ben,new_health,new_area,new_def = next_primals
            old_injury = np.maximum(0,-old_health)
            new_injury = np.maximum(0,-new_health)
            value = (new_ben-old_ben)-(next_cost-cost[cc])*prices[cc,0]
            value += (old_injury-new_injury)*w_slope[cc] + (old_area-new_area)*.022
            value += (np.maximum(old_def,0.)-np.maximum(new_def,0.))*terminal_pen
            take = (new_health>=np.minimum(-.32,old_health)) & (value>=temp[cc]*np.log(rng.random(len(cc))))
            if epoch%7==5:
                take &= new_health>=0.
            pick = cc[take]
            schedule[pick] = candidate[pick]
            cost[pick]=next_cost[take]
            for prev,after in zip(primals,next_primals):
                prev[pick]=after[take]
        if not have.all():
            merit = primals[1]-20*np.maximum(0.,primals[3])
            imp = merit>self.rough_val[ids]
            self.rough_val[ids[imp]]=merit[imp]
            self.rough_schedule[ids[imp]]=schedule[imp]

    def dp_oral(self, timeweight, price, drug, penalty=None, memory=4):
        """Finite-memory DP over the two meal doses, plus a backward trace."""
        n = timeweight.shape[1]
        states = 3**memory
        small = states//3
        index = np.arange(states)
        prev = index//small
        history = (sum((index//(3**(memory-1-p))%3)*.25**(p+1) for p in range(memory))).astype('f')
        base = np.arange(3,dtype=np.float32)[:,None]+history[None,:]
        first = np.maximum(0.,base-self.threshold[drug]).astype('f')
        second = np.maximum(0.,.5*base-self.threshold[drug]).astype('f')
        value = np.full((states,n),-np.inf,dtype='f')
        value[0] = 0.
        rows = np.arange(n)
        trace = np.empty((2*self.days,states,n), dtype=np.uint8)
        for turn in range(2*self.days):
            step = 2*turn+1
            one = timeweight[step]
            two = timeweight[step+1] if step+1<self.steps else 0.
            step_price = price if penalty is None else price+penalty[turn]
            newval = np.empty_like(value)
            unrestricted = turn%2==0
            for qty in range(3):
                reward = first[qty,:,None]*one + second[qty,:,None]*two - (qty*step_price)
                alt = (value+reward).reshape(small,3,n)
                best = alt.max(axis=1)
                back = alt.argmax(axis=1)
                if qty==2 and not unrestricted:
                    best[(2*small)//3:] = -np.inf
                newval[qty*small:(qty+1)*small] = best
                trace[turn,qty*small:(qty+1)*small] = back
            value = newval
        state = value.argmax(axis=0)
        result = np.zeros((n,self.days),np.uint16)
        for turn in range(2*self.days-1,-1,-1):
            result[:,turn//2] |= ((state//small)<<(2*(turn%2))).astype('H')
            state = ((state%small)*3)+trace[turn,state,rows]
        return result

    def dp_iv(self, timeweight, price, penalty=None):
        """Interval DP with a carryover correction between successive infusions."""
        if not hasattr(self,'iv_precomputed'):
            # Each isolated action is a single dose; split doses remain in the local search.
            codes = np.array([qty<<(2*slot) for qty in (3,2,1) for slot in range(4)],dtype='H')
            length = len(codes)
            shifts = 2*np.arange(4)
            dosing = ((codes[:,None] >> shifts)&3).astype(np.float32)
            maximum = min(self.steps,44)
            c = np.zeros((length,maximum),dtype='f')
            for step in range(1,maximum):
                c[:,step] = .75*c[:,step-1] + (dosing[:,step-1] if step<=4 else 0.)
            threshold = self.threshold[1]
            effect = np.maximum(0.,c-threshold).astype('f')
            corrections = {}
            for gap in range(3,min(9,self.days)):
                lag = np.pad(c[:,4*gap:],((0,0),(0,4*gap)))
                corrections[gap] = (np.maximum(0.,lag[:,None,:]+c[None,:,:]-threshold)-np.maximum(0.,lag[:,None,:]-threshold)-effect[None,:,:]).astype('f')
            self.iv_precomputed = codes,effect,corrections
        codes,effect,corrections = self.iv_precomputed
        n = timeweight.shape[1]
        count,span = effect.shape
        hold = np.empty((self.days,count,n),dtype='f')
        back = np.empty((self.days,count,n),dtype=np.int16)
        prefix = np.zeros((self.days,n),dtype='f')
        back_prefix = np.full((self.days,n),-1,dtype=np.int16)
        price = price*np.repeat((6,4,2),4)[:,None]
        transpose = timeweight.T.copy().T
        rows = np.arange(n)
        for day in range(self.days):
            forecasting = transpose[4*day:4*day+span]
            length = len(forecasting)
            reward = effect[:,:length]@forecasting-price
            if penalty is not None:
                this = penalty[day] if penalty.ndim==3 else penalty[day][None,:]
                reward -= np.tile(np.broadcast_to(this,(4,n)),(3,1)) * np.repeat((3,2,1),4)[:,None]
            if day>=3:
                val = np.broadcast_to(prefix[day-3],(count,n)).copy()
                path = np.broadcast_to(back_prefix[day-3],(count,n)).copy()
            else:
                val = np.zeros((count,n),dtype='f')
                path = np.full((count,n),-1,dtype=np.int16)
            for gap,correct in corrections.items():
                prev_day = day-gap
                if prev_day<0:
                    break
                # The exact nearest-infusion correction dominates further residual terms.
                active = correct[:,:,:length].reshape(-1,length)@forecasting
                active = active.reshape(count,count,n)+hold[prev_day,:,None,:]
                opt = active.max(axis=0)
                better = opt>val
                if better.any():
                    back_code = active.argmax(axis=0)
                    val[better] = opt[better]
                    path[better] = (prev_day*count+back_code)[better]
            hold[day] = val+reward
            back[day] = path
            best = hold[day].argmax(axis=0)
            top = hold[day,best,rows]
            improve = top>(prefix[day-1] if day>0 else 0.)
            prefix[day] = np.maximum(top,prefix[day-1] if day>0 else 0.)
            back_prefix[day] = np.where(improve, day*count+best,back_prefix[day-1] if day>0 else -1)
        result = np.zeros((n,self.days),dtype='H')
        state = back_prefix[-1].copy()
        for _ in range((self.days+2)//3):
            active = np.flatnonzero(state>=0)
            if active.size==0:
                break
            day,ac = np.divmod(state[active],count)
            result[active,day] = codes[ac]
            state[active] = back[day,ac,active]
        return result

    def calc_tumor_weights(self, ids, extra=None):
        coef = self.nominal[ids].copy()
        if extra is not None:
            coef += (extra[:,:,:,None]*self.coeff[ids]).sum(axis=(1,2))
        return (self.temporalf@coef.reshape(-1,3,5).transpose(0,2,1)).transpose(2,1,0).copy()

    def dp_seed(self, epoch, chosen):
        rng = self.rng
        n = self.n
        if chosen is None:
            return
        common = np.full(n,self.last_price or .068,dtype='f')
        for spread,cycle in ((.003,0),(.010,1),(.023,2)) if epoch==0 else ((.01,epoch),):
            price = (common + rng.normal(0.,spread,n).astype('f')).clip(.003,.20)
            previous = self.plans[self.ids,chosen]
            coef = None
            if cycle%3:
                features,_,_ = self.simulate(previous,self.susc)
                reduction = (features[:,self.phasemap].reshape(-1,3,6,3).transpose(0,2,3,1)*self.gain).sum(axis=-1)
                requirement = self.limit_deficit-reduction
                difficulty = requirement.max(axis=2)
                # Nudge effects upward on borderline cell types of promising scenarios.
                order = np.argsort(difficulty,axis=1)
                coverage = np.cumsum(self.prob[order],axis=1)
                scenario = np.empty_like(coverage)
                np.put_along_axis(scenario,order,coverage,axis=1)
                coef = np.exp(-np.square((requirement+.07)/.41)) * ((scenario<=14)&(difficulty<.5))[:,:,None]
                coef *= rng.uniform(.0,.34,(n,1,1))
                price *= 1.+coef.sum(axis=(1,2))*.36
            weights = self.calc_tumor_weights(self.ids,coef)
            variety = rng.normal(1.,.018 if cycle==0 else .10,(3,n))
            weights *= variety[:,None,:]
            guide = (None,None,None)
            if cycle%4>=2:
                # Linearized toxicity pricing for tight high-susceptibility courses.
                health = self.health_path(previous,self.susc)
                limited = np.maximum(82.4-health,0.)*.016
                impulse = np.zeros_like(health)
                for t in range(self.steps-1,-1,-1):
                    impulse[t] = limited[t]+(impulse[t+1]*(31/32) if t+1<self.steps else 0.)
                peak = np.maximum(0.,np.max(82.4-health,axis=0))
                shadow = impulse / np.maximum(1.,np.sum(limited>0,axis=0)**.65)
                shadow *= self.susc
                oral = shadow[3:self.steps:2]
                oral = np.pad(oral,((0,2*self.days-len(oral)),(0,0)))
                iv = shadow[3:self.steps:4]
                guide = (oral*.33,iv*1.05,oral*.38)
            d0 = self.dp_oral(weights[0],price,0,guide[0],memory=3)
            d1 = self.dp_iv(weights[1],price,guide[1])
            d2 = self.dp_oral(weights[2],price,2,guide[2],memory=3)
            original = list(self.unpack(previous))
            for mask in (7,5,2,1,4,3,6):
                plan = self.pack([ [d0,d1,d2][drug] if mask&(1<<drug) else original[drug] for drug in range(3)])
                v,w,area,df = self.proc(plan)
                self.archive(plan,self.ids,self.resource(plan),v,w,df)
            if cycle>=1:
                chosen = self.allocate() if time.monotonic()<self.time_end else chosen

    def health_path(self, plans, susc):
        c = np.zeros((3,len(plans)))
        delays = np.zeros((3,len(plans)))
        path = np.empty((self.steps,len(plans)))
        w = np.full(len(plans),self.initial,dtype='d')
        t = 0
        for packed in plans.T:
            codes = self.unpack(packed)
            for slot in range(4):
                delays[t%3] = (c[0]/1024.+c[1]/640.+c[2]/896.)*(1+susc)
                grid = np.floor(w*.5+.5)*2.
                grid[grid<=80] = 0.
                w += (self.initial-w)*self.turnover-grid*delays[(t+1)%3]
                path[t] = w
                for drug in range(3):
                    c[drug] *= self.ret[drug]
                    if slot%2==0 or drug==1:
                        c[drug] += self.unpacked[drug,slot,codes[drug]]
                t += 1
        return path

    def reference(self, chosen):
        wt = self.calc_tumor_weights(self.ids)
        p = np.float32(self.last_price)
        plan = self.pack([self.dp_oral(wt[0],p,0,memory=4),self.dp_iv(wt[1],p),self.dp_oral(wt[2],p,2,memory=4)])
        v,w,_,df = self.proc(plan)
        merit = v-p*self.resource(plan)
        self.priority_plan = plan
        self.priority = np.maximum(0.,merit-(self.vals[self.ids,chosen]-p*chosen))
        self.archive(plan,self.ids,self.resource(plan),v,w,df)
        self.ref_price = p

    def constrained_seed(self, epoch, chosen):
        if chosen is None or not hasattr(self,'priority'):
            return
        rng = self.rng
        live = self.priority + rng.exponential(.008,self.n)
        ids = np.sort(np.argpartition(live,-1450)[-1450:])
        n = len(ids)
        nids = np.arange(n)
        init = self.priority_plan[ids]
        old = self.plans[ids,chosen[ids]]
        price = (self.last_price + rng.normal(0.,.0055 if epoch else .0020,n)).astype('f').clip(.032,.113)
        variants = np.array([[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,2,3,4]])
        case_scale = rng.uniform(.6,1.45,(n,1,1)).astype('f')
        center = rng.uniform(81.015,81.26,(1,n)).astype('f')
        susceptible = self.susc[ids]>0
        
        def forecast(plan):
            features,_,_ = self.simulate(plan,self.susc[ids])
            reduction = (features[:,self.phasemap].reshape(-1,3,6,3).transpose(0,2,3,1)*self.gain[ids]).sum(axis=-1)
            return self.limit_deficit[ids]-reduction

        unmet = forecast(init)
        incumbent_unmet = forecast(old)
        chosen_scen = unmet[:,variants].max(axis=3)
        prior_scen = incumbent_unmet[:,variants].max(axis=3)
        scores = np.maximum(0.,chosen_scen).sum(axis=2) + .12*np.maximum(0.,prior_scen).sum(axis=2)
        if epoch:
            scores += rng.gumbel(0.,.095,scores.shape)
        selection = variants[scores.argmin(axis=1)]
        allowed = np.zeros((n,6,1),dtype=bool)
        allowed[nids[:,None],selection,0] = True
        mult = np.zeros_like(unmet)
        mu = np.zeros((self.steps,n),dtype='f')
        if not hasattr(self,'plasma_load_matrix'):
            jump = np.arange(self.steps)[:,None]-np.arange(self.steps)[None,:]-(self.delay+1)
            a = 1.-self.turnover
            self.plasma_load_matrix = []
            for drug in range(3):
                b = self.ret[drug]
                term = ((a**(jump+1)-b**(jump+1))/(a-b))*(168./self.divisor[drug])
                term[jump<0] = 0.
                self.plasma_load_matrix.append(term.astype('f').T.copy())
        forcing = init
        if not hasattr(self,'dual_plans'):
            self.dual_plans = np.repeat(self.priority_plan[:,None,:],3,axis=1)
        for iteration in range(10):
            if time.monotonic()+1.4>=self.time_end:
                break
            path = self.health_path(forcing,self.susc[ids])
            shortage = (center-path)*susceptible
            guide = np.exp(np.minimum(0.,(shortage-shortage.max(axis=0))*4))
            guide /= guide.sum(axis=0)
            stepx = (.014 / (1.+iteration*.40)**.75) * rng.uniform(.82,1.22)
            mu = np.clip(mu+stepx*(np.maximum(0.,shortage)*guide + np.minimum(0.,shortage)*np.minimum(mu*80,.08)),0.,.16).astype('f')
            mult = np.clip(mult + (.21/(1.+.30*iteration)**.62) * case_scale * (unmet+.015)*allowed,0.,2.4)
            weights = self.calc_tumor_weights(ids,mult)
            toxprice = [factor@mu for factor in self.plasma_load_matrix]
            new = [self.dp_oral(weights[0],price,0,toxprice[0][::2],memory=3),
                   self.dp_iv(weights[1],price,toxprice[1].reshape(self.days,4,n)),
                   self.dp_oral(weights[2],price,2,toxprice[2][::2],memory=3)]
            forcing = self.pack(new)
            if iteration in (2,5,9):
                self.dual_plans[ids,(2,5,9).index(iteration)] = forcing
            v,w,_,df = self.proc(forcing,ids)
            self.archive(forcing,ids,self.resource(forcing),v,w,df)
            if iteration%2:
                baseline = list(self.unpack(old))
                for drug in range(3):
                    dose = self.pack([new[j] if j==drug else baseline[j] for j in range(3)])
                    v,w,_,df = self.proc(dose,ids)
                    self.archive(dose,ids,self.resource(dose),v,w,df)
            unmet = forecast(forcing)

    def coordinated(self, plans, donor, hard):
        rng = self.rng
        n = len(plans)
        row = np.arange(n)
        size = self.days
        result = plans.copy()
        kind = rng.random(n)
        day = rng.integers(size,size=n)
        near = (day+rng.choice([-3,-2,-1,1,2,3],size=n)).clip(0,size-1)
        near = np.where(near==day,(near+1)%size,near)
        # Paired oral moves, preserving weighted stock and often improving binding effects.
        seg = kind<.45
        pos = row[seg]
        a,b = day[seg],near[seg]
        z = rng.random(len(pos))<.47
        b[z] = a[z]
        source = rng.choice([0,2],size=len(pos))
        dest = 2-source
        sa, sb = source*2,dest*2
        av, bv = (result[pos,a]>>sa)&15, (result[pos,b]>>sb)&15
        count_a,count_b = self.popcount[av],self.popcount[bv]
        keep = (count_a>0)&(count_b<3)
        pos,a,b,source,dest,sa,sb,count_a,count_b = [x[keep] for x in (pos,a,b,source,dest,sa,sb,count_a,count_b)]
        qty = np.minimum(count_a,np.minimum(3-count_b,rng.choice([1,1,1,2,3],size=len(pos))))
        r1 = self.random_code(source,count_a-qty)
        r2 = self.random_code(dest,count_b+qty)
        result[pos,a] = (result[pos,a]&(~(np.uint16(15)<<sa.astype('H'))))|(r1<<sa.astype('H'))
        result[pos,b] = (result[pos,b]&(~(np.uint16(15)<<sb.astype('H'))))|(r2<<sb.astype('H'))
        # Retiming a chain of nearby infusions avoids deleting the entire train.
        seg = (kind>=.45)&(kind<.72)
        rr = row[seg]
        interval = np.arange(size)[None,:]
        a = day[seg,None]
        b = a+rng.choice([1,3,4,6,7,9,10,13],size=(len(rr),1))
        shift = rng.choice([-2,-1,1,2],size=(len(rr),1))
        iv = plans[rr]>>8
        old_span = (interval>=a)&(interval<b)
        new_span = (interval>=a+shift)&(interval<b+shift)
        shifted = np.where(new_span,np.take_along_axis(np.where(old_span,iv,0),np.clip(interval-shift,0,size-1),axis=1),0)
        mask = (interval-shift>=0)&(interval-shift<size)
        shifted = np.where(mask,shifted,0)
        rest = np.where(old_span,0,iv)
        for offset in (-2,-1,0,1,2):
            rest = np.where(np.roll(shifted,offset,axis=1)>0,0,rest)
        result[rr] = (result[rr]&255)|((shifted|rest).astype('H')<<8)
        # Exchange infusion and oral stock on a small block or graft a donor fragment.
        seg = (kind>=.72)&(kind<.90)
        rr = row[seg]
        a,b = day[seg],near[seg]
        use_donor = rng.random(len(rr))<.5
        full = donor[rr,a]
        curr = plans[rr,a]
        drug = rng.choice([0,2],size=len(rr))
        sh = (drug*2).astype('H')
        v = self.popcount[(result[rr,b]>>sh)&15]
        old_iv = self.popcount[curr>>8]
        new_iv = self.popcount[full>>8]
        oral = np.clip(v+np.clip(2*(old_iv-new_iv),-2,2),0,3)
        replacement = self.random_code(drug,oral)
        result[rr,b] = (result[rr,b]&~(np.uint16(15)<<sh))|(replacement<<sh)
        result[rr,a] = (result[rr,a]&255)|(full&65280)
        result[rr[use_donor],a[use_donor]] = full[use_donor]
        for offset in (-2,-1,1,2):
            alt = a+offset
            mask = (full>255)&(alt>=0)&(alt<size)
            result[rr[mask],alt[mask]] &= 255
        flip = kind>=.90
        rr = row[flip]
        a,b = day[flip],near[flip]
        result[rr,a] = (plans[rr,a]&65280)|(plans[rr,b]&255)
        result[rr,b] = (plans[rr,b]&65280)|(plans[rr,a]&255)
        return result

    def recombine(self, epoch, chosen):
        """Enumerate combinations of elite individual drug trajectories."""
        if chosen is None or not hasattr(self,'priority'):
            return
        rng = self.rng
        merit = self.priority + rng.exponential(.009,self.n)
        nsel = 1450
        selected = np.sort(np.argpartition(merit,-nsel)[-nsel:])
        common = self.last_price
        grid = np.arange(self.maxstock+1,dtype='f')
        price_grid = np.asarray([-.014,-.007,-.003,0,.002,.005,.011],dtype='f')+common
        for begin in range(0,nsel,48):
            if time.monotonic()+1.5>=self.time_end:
                break
            ids = selected[begin:begin+48]
            size = len(ids)
            chosen_sub = chosen[ids]
            scores = self.vals[ids]
            cost_src = [chosen_sub]
            for p in price_grid[[0,2,4,6]]:
                cost_src.append((scores-p*grid).argmax(axis=1))
            for shift in [-9,-5,-3,-1,1,3,5,9]:
                target = chosen_sub+shift
                cost_src.append((scores-common*grid-.04*np.abs(grid-target[:,None])).argmax(axis=1))
            plans = np.column_stack(cost_src)
            options = np.concatenate([self.plans[ids[:,None],plans],self.priority_plan[ids,None]],axis=1)
            if hasattr(self,'dual_plans'):
                options = np.concatenate([options,self.dual_plans[ids]],axis=1)
            count = options.shape[1]
            features,_,_ = self.simulate(options.reshape(-1,self.days),np.repeat(self.susc[ids],count))
            features = features.reshape(size,count,15)
            codes = self.unpack(options)
            doses = [self.popcount[drug].sum(axis=2,dtype=np.int16) for drug in codes]
            total_stock = (doses[0][:,:,None,None]+2*doses[1][:,None,:,None]+doses[2][:,None,None,:])
            eff = (features[:,:,self.phasemap].reshape(size,count,3,6,3) * self.gain[ids].transpose(0,3,1,2)[:,None])
            q = eff[:,:,:,0,:].sum(axis=3)
            nominal = q[:,:,0,None,None]+q[:,None,:,1,None]+q[:,None,None,:,2]
            surgery = np.zeros_like(nominal,dtype=np.int8)
            for k in range(6):
                joint = np.ones_like(nominal,dtype=bool)
                for q in range(3):
                    effect = eff[:,:,0,k,q][:,:,None,None]+eff[:,:,1,k,q][:,None,:,None]+eff[:,:,2,k,q][:,None,None,:]
                    joint &= effect>=self.limit_deficit[ids,k,q][:,None,None,None]+3.e-6
                surgery += joint*self.prob[k]
            allowed = surgery>=self.required
            adjust = np.zeros_like(nominal,dtype='f')
            if hasattr(self,'plasma_load_matrix') and (self.susc[ids]>0).any():
                play = self.plans[ids,chosen_sub]
                path = self.health_path(play,self.susc[ids]).T
                watch = np.argsort(path,axis=1)[:,:6]
                for hit in range(watch.shape[1]):
                    wtime = watch[:,hit]
                    coeff = [matrix[:,wtime].T for matrix in self.plasma_load_matrix]
                    costs = []
                    for drug in range(3):
                        administration = np.empty((size,count,self.steps),dtype='f')
                        for slot in range(4):
                            administration[:,:,slot::4] = self.unpacked[drug,slot,codes[drug]]
                        delta = administration-administration[:,0:1,:]
                        costs.append(np.einsum('nst,nt->ns',delta,coeff[drug],optimize=False))
                    excess = costs[0][:,:,None,None]+costs[1][:,None,:,None]+costs[2][:,None,None,:]+(81.-path[np.arange(size),wtime])[:,None,None,None]
                    np.maximum(adjust,excess,out=adjust)
                adjust *= self.susc[ids,None,None,None]
            potential = np.where(allowed,nominal - (.055+.023*(epoch%5))*adjust,-np.inf)
            flattened = potential.reshape(size,-1)
            unit = total_stock.reshape(size,-1)
            nominees = []
            for price in price_grid:
                merit = flattened-price*unit
                top = np.argpartition(merit,-5,axis=1)[:,-5:]
                nominees.append(top)
            all_candidates = np.concatenate(nominees,axis=1)
            all_candidates.sort(axis=1)
            for pick in range(all_candidates.shape[1]):
                alt = all_candidates[:,pick]
                include = np.isfinite(flattened[np.arange(size),alt])
                if pick>0:
                    include &= alt!=all_candidates[:,pick-1]
                ii = np.flatnonzero(include)
                a,b,c = np.unravel_index(alt[ii],(count,count,count))
                dose = self.pack([codes[0][ii,a],codes[1][ii,b],codes[2][ii,c]])
                inv = self.resource(dose)
                nv,nw,_,nf = self.proc(dose,ids[ii])
                self.archive(dose,ids[ii],inv,nv,nw,nf)

    def share_elites(self, epoch):
        rng = self.rng
        price = rng.normal(self.last_price,.006+(epoch%4)*.009,(self.n,1)).clip(0.,.25)
        dose = self.cheap_choices(price,self.ids)
        donors = self.plans[self.ids,dose]
        for susc in (0,1):
            plans = np.unique(donors[self.susc==susc],axis=0)
            if len(plans)>1200:
                plans = plans[rng.choice(len(plans),1200,replace=False)]
            for group in np.array_split(plans,max(1,(len(plans)+799)//800)):
                if len(group) and time.monotonic()<self.time_end:
                    self.add_pool(group,susc)

    def run(self):
        self.pool(size=768)
        chosen = self.allocate()
        epoch = 0
        if SECONDS>=65 and chosen is not None:
            self.dp_seed(0,chosen)
            chosen = self.allocate()
            if time.monotonic()+14<self.time_end:
                self.reference(chosen)
                self.constrained_seed(0,chosen)
                chosen = self.allocate()
        while time.monotonic()<self.time_end:
            if epoch<3 or (epoch%14==0 and epoch<80) or chosen is None:
                self.pool(size=640)
            if time.monotonic()>=self.time_end:
                break
            if chosen is not None and epoch>0 and epoch%6==0 and time.monotonic()+7<self.time_end:
                self.share_elites(epoch//6)
            if chosen is not None and epoch>0 and epoch%22==7 and time.monotonic()+15<self.time_end:
                self.dp_seed(epoch,chosen)
            if chosen is not None and epoch%15==9 and time.monotonic()+15<self.time_end:
                self.reference(chosen)
                self.constrained_seed(epoch,chosen)
            if chosen is not None and epoch%20==4 and time.monotonic()+5<self.time_end:
                self.recombine(epoch,chosen)
            self.optimize_epoch(epoch,chosen)
            chosen = self.allocate()
            epoch+=1
        self.allocate()
        if not np.isfinite(self.best_out):
            raise RuntimeError('no feasible pooled incumbent found')


if __name__ == '__main__':
    if len(sys.argv)!=3:
        raise SystemExit('usage: solver.py INSTANCE_PATH OUTPUT_PATH')
    Solver(Path(sys.argv[1]),Path(sys.argv[2])).run()
