import os
import sys
import time

START = time.monotonic()
SECONDS = int(os.environ['ORTOPIA_SECONDS_LEFT'])
for var in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[var] = '1'

import base64
import ctypes
import io
import json
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

import numpy as np


CPP = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>

struct State {
    int p[32];
    uint32_t a, r;
};

struct Search {
    int n, k, na, nr;
    const int *aa, *rr, *call;
    const double *d, *beg, *end, *ca, *cr, *oa, *orr;
    double rend;
    uint64_t seed;
    std::vector<double> scratch;

    uint32_t rnd() {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        return (seed * UINT64_C(2685821657736338717)) >> 32;
    }
    int ri(int m) { return rnd() % m; }
    double unif() { return (rnd() + 0.5) * (1.0 / 4294967296.0); }
    int aof(const State& s, int i) const { return aa[2*i + ((s.a >> i)&1)]; }
    int rof(const State& s, int i) const { return rr[2*i + ((s.r >> i)&1)]; }

    double eval(const State& s, double cutoff = 1.e100) {
        int al[32], rl[32], av[32], rv[32], pa[32], pr[32];
        std::fill(al, al+na, -1);
        std::fill(rl, rl+nr, -1);
        double val = 0;
        for (int h=0; h<n; ++h) {
            int i=s.p[h], a=aof(s,i), r=rof(s,i);
            av[i]=a; rv[i]=r; pa[i]=al[a]; pr[i]=rl[r];
            if (al[a]<0 && call[a]) val+=ca[a];
            if (rl[r]<0) val+=cr[r];
            al[a]=rl[r]=i;
        }
        if (val > cutoff) return val;
        double *buf=scratch.data();
        for (int h=0; h<n; ++h) {
            int i=s.p[h], a=av[i], r=rv[i], x=pa[i], y=pr[i];
            double* out=buf+i*k;
            const double *di=d+i*k;
            double b=std::max(0.0,beg[a]);
            if (x<0 && y<0) {
                for (int j=0;j<k;++j) out[j]=di[j]+b;
            } else if (x<0) {
                const double *v=buf+y*k;
                for (int j=0;j<k;++j) out[j]=di[j]+std::max(b,v[j]);
            } else if (y<0 || x==y) {
                const double *u=buf+x*k;
                for (int j=0;j<k;++j) out[j]=di[j]+u[j];
            } else {
                const double *u=buf+x*k, *v=buf+y*k;
                for (int j=0;j<k;++j) out[j]=di[j]+std::max(u[j],v[j]);
            }
            if (al[a]==i && !call[a]) {
                double z=0, e=end[a];
                for (int j=0;j<k;++j) z+=std::max(0.0,out[j]-e);
                val+=z*(oa[a]/k);
            }
            if (rl[r]==i) {
                double z=0, e=rend;
                for (int j=0;j<k;++j) z+=std::max(0.0,out[j]-e);
                val+=z*(orr[r]/k);
            }
            if (val > cutoff) return val;
        }
        return val;
    }

    void insert(State& s, int from, int to) {
        int i=s.p[from];
        if (from<to) std::memmove(s.p+from,s.p+from+1,(to-from)*sizeof(int));
        if (from>to) std::memmove(s.p+to+1,s.p+to,(from-to)*sizeof(int));
        s.p[to]=i;
    }

    // Sample a different topological ordering of the same resource sequences.
    void reshuffle(State& s) {
        uint32_t dep[32], done=0;
        int al[32], rl[32];
        std::fill(al,al+na,-1);
        std::fill(rl,rl+nr,-1);
        for (int h=0;h<n;++h) {
            int i=s.p[h], a=aof(s,i), r=rof(s,i);
            dep[i]=0;
            if (al[a]>=0) dep[i]|=uint32_t(1)<<al[a];
            if (rl[r]>=0) dep[i]|=uint32_t(1)<<rl[r];
            al[a]=rl[r]=i;
        }
        for (int h=0;h<n;++h) {
            int choices[32], m=0;
            for (int i=0;i<n;++i)
                if (!(done&(uint32_t(1)<<i)) && !(dep[i]&~done)) choices[m++]=i;
            int i=choices[ri(m)];
            s.p[h]=i; done|=uint32_t(1)<<i;
        }
    }

    void mutate(State& s, bool fixed) {
        int f=ri(100), h=ri(n), i=s.p[h];
        if (f<9 && !fixed) {
            bool room=ri(2);
            int res=room ? rof(s,i) : aof(s,i);
            uint32_t mask=0;
            for (int j=0;j<n;++j)
                if ((room ? rof(s,j) : aof(s,j)) == res) mask|=uint32_t(1)<<j;
            if (room) s.r^=mask; else s.a^=mask;
            if (ri(2)) insert(s,h,ri(n));
            return;
        }
        if (!fixed && f<62) {
            int flags=1+ri(3);
            if (flags&1) s.a^=uint32_t(1)<<i;
            if (flags&2) s.r^=uint32_t(1)<<i;
            if (f<34) return;
        }
        int dest=ri(n);
        if (ri(3)==0) {
            int aa0=aof(s,i), rr0=rof(s,i), candidates[32], m=0;
            for (int t=0;t<n;++t) {
                int j=s.p[t];
                if (j!=i && (aof(s,j)==aa0 || rof(s,j)==rr0)) candidates[m++]=t;
            }
            if (m) dest=candidates[ri(m)];
        }
        if (f>=90) std::swap(s.p[h],s.p[dest]);
        else insert(s,h,dest);
    }

    void descend(State& s, double& v, int passes, bool fixed) {
        for (int step=0;step<passes;++step) {
            State best=s;
            double bv=v;
            int av[32],rv[32];
            for (int i=0;i<n;++i) {av[i]=aof(s,i);rv[i]=rof(s,i);}
            int offset=ri(n);
            for (int t=0;t<n;++t) {
                int h=(offset+t)%n, i=s.p[h];
                int rest[32], m=0;
                for (int j=0;j<n;++j) if (j!=h) rest[m++]=s.p[j];
                for (int f=0; f<(fixed?1:4); ++f) {
                    State q=s;
                    if (f&1) q.a^=uint32_t(1)<<i;
                    if (f&2) q.r^=uint32_t(1)<<i;
                    int ai=aof(q,i), ir=rof(q,i), old=0, rank=0;
                    if (!f) for (int z=0;z<h;++z) old+=(av[rest[z]]==ai || rv[rest[z]]==ir);
                    for (int z=0;z<=m;++z) {
                        if (z<m && av[rest[z]]!=ai && rv[rest[z]]!=ir) continue;
                        if (f || rank!=old) {
                            std::memcpy(q.p,rest,z*sizeof(int));
                            q.p[z]=i;
                            std::memcpy(q.p+z+1,rest+z,(m-z)*sizeof(int));
                            double e=eval(q,bv);
                            if (e < bv-1.e-8) {bv=e;best=q;}
                        }
                        ++rank;
                    }
                }
            }
            if (bv>=v-1.e-8 || step%3==0) {
                for (int j=0;j<n;++j) for (int h=0;h<j;++h) {
                    State q=s;
                    std::swap(q.p[h],q.p[j]);
                    double e=eval(q,bv);
                    if (e < bv-1.e-8) {bv=e;best=q;}
                }
            }
            if (!fixed && bv>=v-1.e-8) {
                for (int j=0;j<n;++j) for (int i=0;i<j;++i) {
                    uint32_t mask=(uint32_t(1)<<i)|(uint32_t(1)<<j);
                    if (av[i]==av[j] || av[i]==aa[2*j] || av[i]==aa[2*j+1] || av[j]==aa[2*i] || av[j]==aa[2*i+1]) {
                        State q=s; q.a^=mask;
                        double e=eval(q,bv);
                        if (e < bv-1.e-8) {bv=e;best=q;}
                    }
                    if (rv[i]==rv[j] || rv[i]==rr[2*j] || rv[i]==rr[2*j+1] || rv[j]==rr[2*i] || rv[j]==rr[2*i+1]) {
                        State q=s; q.r^=mask;
                        double e=eval(q,bv);
                        if (e < bv-1.e-8) {bv=e;best=q;}
                    }
                }
            }
            if (bv>=v-1.e-8) break;
            s=best; v=bv;
        }
    }

    void run(State& s, int mode, int passes, int steps) {
        if (mode!=0) reshuffle(s);
        bool fixed=mode==3 || mode==4;
        if (mode==1 || mode==4) {
            for (int i=0;i<steps;++i) mutate(s,fixed);
        }
        double v=eval(s);
        if (mode==2 || mode==3) {
            State best=s;
            double bv=v;
            double temperature=std::max(0.01,v*(0.018+0.052*unif()));
            double decay=std::pow(0.018,1.0/std::max(1,steps));
            for (int z=0;z<steps;++z) {
                State q=s;
                mutate(q,fixed);
                if (z%37==0) mutate(q,fixed);
                double threshold=v-temperature*std::log(unif());
                double e=eval(q,threshold);
                if (e<=threshold) {s=q;v=e;}
                if (e<bv-1.e-8) {best=q;bv=e;}
                temperature*=decay;
                if (z%127==126) reshuffle(s);
            }
            s=best; v=bv;
        }
        descend(s,v,passes,fixed);
    }
};

extern "C" void improve(int n,int k,int na,int nr,const int* aa,const int* rr,
                        const int* call,const double* d,const double* beg,
                        const double* end,const double* ca,const double* cr,
                        const double* oa,const double* orr,double rend,
                        int* p,uint32_t* masks,int mode,int passes,int steps,uint64_t seed) {
    Search solver{n,k,na,nr,aa,rr,call,d,beg,end,ca,cr,oa,orr,rend,seed|1,
                  std::vector<double>(size_t(n)*k)};
    State s{};
    std::memcpy(s.p,p,n*sizeof(int));
    s.a=masks[0]; s.r=masks[1];
    solver.run(s,mode,passes,steps);
    std::memcpy(p,s.p,n*sizeof(int));
    masks[0]=s.a; masks[1]=s.r;
}
'''


def load_accelerator(directory, timeout):
    cc = shutil.which('g++') or shutil.which('c++') or shutil.which('clang++')
    if cc is None:
        return None
    src = Path(directory) / 'local.cpp'
    lib = Path(directory) / 'local.so'
    src.write_text(CPP)
    for tune in (['-march=native'], []):
        try:
            subprocess.run([cc, '-std=c++17', '-O3', '-ffast-math', '-shared', '-fPIC', *tune,
                            str(src), '-o', str(lib)], check=True, timeout=timeout,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            dll = ctypes.CDLL(str(lib))
            fn = dll.improve
            fn.argtypes = ([ctypes.c_int] * 4 + [ctypes.c_void_p] * 10 +
                           [ctypes.c_double] + [ctypes.c_void_p] * 2 +
                           [ctypes.c_int] * 3 + [ctypes.c_uint64])
            fn.restype = None
            return fn
        except (OSError, subprocess.SubprocessError, AttributeError):
            pass
    return None


class Problem:
    def __init__(self, filename, target):
        path = Path(filename)
        meta = json.loads(path.read_text())
        with np.load(path.parent / meta.get('data_file', 'data.npz'), allow_pickle=False) as data:
            self.staff = np.ascontiguousarray(data['staff'], dtype=np.int32)
            self.room = np.ascontiguousarray(data['room'], dtype=np.int32)
            self.call = np.ascontiguousarray(data['on_call'], dtype=np.int32)
            self.dur = np.ascontiguousarray(data['duration'].T, dtype=np.float64)
            for dest, src in [('beg', 'shift_start'), ('end', 'shift_end'), ('ac', 'staff_open'),
                              ('rc', 'room_open'), ('ao', 'staff_ot'), ('ro', 'room_ot')]:
                setattr(self, dest, np.ascontiguousarray(data[src], dtype=np.float64))
        self.rend = float(meta['room_end'])
        self.target = Path(target)
        self.n, self.S = self.dur.shape
        self.na, self.nr = len(self.ac), len(self.rc)
        self.reg = np.flatnonzero(self.call == 0)
        self.on = np.flatnonzero(self.call)
        self.ids = np.arange(self.n)
        self.rng = np.random.default_rng(int(meta.get('seed', 0)) ^ 0xa17a211)
        self.mean = self.dur.mean(axis=1, keepdims=True)
        self.pairs = [(i, j) for i in range(self.n) for j in range(i+1, self.n)
                      if set(self.staff[i]).intersection(self.staff[j]) or
                      set(self.room[i]).intersection(self.room[j])]
        self.native = None
        self.best = None
        self.best_score = math.inf
        self.archive = []
        self.seen = set()
        self.last_export = -math.inf
        self.exported_score = math.inf

    def choices(self, plan):
        _, ab, rb = plan
        ax = (ab >> self.ids) & 1
        rx = (rb >> self.ids) & 1
        return ax, rx, self.staff[self.ids, ax], self.room[self.ids, rx]

    def evaluate(self, plan, d=None, export=False):
        if d is None:
            d = self.dur
        p = plan[0]
        ax, rx, a, r = self.choices(plan)
        lasta = [-1]*self.na
        lastr = [-1]*self.nr
        c = np.empty_like(d)
        starts = np.empty_like(d) if export else None
        for i in p:
            ai, ri = a[i], r[i]
            x, y = lasta[ai], lastr[ri]
            s = max(0.0, self.beg[ai])
            if x >= 0:
                s = c[x]
            if y >= 0 and y != x:
                s = np.maximum(s, c[y])
            np.add(d[i], s, out=c[i])
            if export:
                starts[i] = s
            lasta[ai] = lastr[ri] = i
        la = np.asarray(lasta)
        lr = np.asarray(lastr)
        used_a = la >= 0
        used_r = lr >= 0
        active_a = used_a[self.on]
        obj = float(self.ac[self.on] @ active_a + self.rc @ used_r)
        staff_over = np.maximum(0.0, c[la[self.reg]] - self.end[self.reg, None])
        room_over = np.maximum(0.0, c[lr] - self.rend)
        staff_over[~used_a[self.reg]] = 0
        room_over[~used_r] = 0
        obj += float(self.ao[self.reg] @ staff_over.mean(axis=1) + self.ro @ room_over.mean(axis=1))
        if not export:
            return obj
        pos = np.empty(self.n, dtype=int)
        pos[p] = self.ids
        direct = np.zeros((len(self.pairs), 2), dtype=bool)
        for z, (i, j) in enumerate(self.pairs):
            if a[i] == a[j] or r[i] == r[j]:
                direct[z, int(pos[j] < pos[i])] = True
        return obj, dict(staff_choice=(ax[:,None] == np.arange(2)),
                         room_choice=(rx[:,None] == np.arange(2)), staff_active=active_a,
                         room_active=used_r, directions=direct,
                         start=np.ascontiguousarray(starts.T),
                         staff_over=np.ascontiguousarray(staff_over.T),
                         room_over=np.ascontiguousarray(room_over.T))

    def key(self, plan):
        p, ab, rb = plan
        _, _, a, r = self.choices(plan)
        la, lr = [-1]*self.na, [-1]*self.nr
        pred = bytearray(2*self.n)
        for i in p:
            ai, ri = a[i], r[i]
            pred[2*i] = la[ai]+1
            pred[2*i+1] = lr[ri]+1
            la[ai] = lr[ri] = i
        return ab, rb, bytes(pred)

    def record(self, plan):
        key = self.key(plan)
        if key in self.seen:
            return None
        if len(self.seen) > 135000:
            self.seen = {e[1] for e in self.archive}
        self.seen.add(key)
        val = self.evaluate(plan)
        if val < self.best_score - 1e-8:
            self.best_score, self.best = val, plan
        if len(self.archive) < 84 or val < self.archive[-1][0]:
            self.archive.append((val, key, plan))
            self.archive.sort(key=lambda x: x[0])
            counts = {}
            keep = []
            for item in self.archive:
                assign = item[1][:2]
                counts[assign] = counts.get(assign, 0)+1
                if counts[assign] <= 3:
                    keep.append(item)
                if len(keep) == 84:
                    break
            self.archive = keep
        return val

    def write(self):
        score, arrays = self.evaluate(self.best, export=True)
        buf = io.BytesIO()
        np.savez_compressed(buf, **arrays)
        result = {'objective': score, 'npz_base64': base64.b64encode(buf.getbuffer()).decode('ascii')}
        tmp = self.target.with_name(self.target.name + '.tmp')
        with tmp.open('w') as out:
            json.dump(result, out, separators=(',', ':'))
        os.replace(tmp, self.target)
        self.last_export = time.monotonic()
        self.exported_score = score

    def sample(self, size):
        if size >= self.S:
            return self.dur
        ix = self.rng.choice(self.S, size, replace=False)
        d = np.ascontiguousarray(self.dur[:,ix])
        mean = d.mean(axis=1, keepdims=True)
        d += np.maximum(-0.7*d.min(axis=1, keepdims=True), self.mean-mean)
        return d

    def init_plan(self, ab=None, rb=None):
        if ab is None:
            ab = int(self.rng.integers(1 << self.n))
        if rb is None:
            rb = int(self.rng.integers(1 << self.n))
        if self.rng.random() < 0.62:
            _, _, a, _ = self.choices((None, ab, rb))
            priority = np.maximum(0, self.beg[a]) + self.rng.normal(0, 55, self.n)
            return np.argsort(priority).astype(np.int32), ab, rb
        return self.rng.permutation(self.n).astype(np.int32), ab, rb

    def mix(self, p1, p2):
        mask = int(self.rng.integers(1 << self.n))
        am = (p1[1] & mask) | (p2[1] & ~mask)
        if self.rng.random() < .5:
            mask = int(self.rng.integers(1 << self.n))
        rm = (p1[2] & mask) | (p2[2] & ~mask)
        if self.rng.random() < .55:
            p = p1[0]
        else:
            x = np.argsort(p1[0])
            y = np.argsort(p2[0])
            alpha = self.rng.uniform(.25, .75)
            p = np.argsort(alpha*x + (1-alpha)*y + self.rng.random(self.n)).astype(np.int32)
        return p, am, rm

    def improve(self, plan, d, mode, passes, steps):
        if self.native is not None:
            p = np.array(plan[0], dtype=np.int32, order='C', copy=True)
            masks = np.array(plan[1:], dtype=np.uint32)
            self.native(self.n, d.shape[1], self.na, self.nr,
                        self.staff.ctypes.data, self.room.ctypes.data, self.call.ctypes.data,
                        d.ctypes.data, self.beg.ctypes.data, self.end.ctypes.data,
                        self.ac.ctypes.data, self.rc.ctypes.data, self.ao.ctypes.data,
                        self.ro.ctypes.data, self.rend, p.ctypes.data, masks.ctypes.data,
                        mode, passes, steps, int(self.rng.integers(1<<62)))
            return p, int(masks[0]), int(masks[1])

        fixed = mode in (3, 4)
        def move(x):
            p, a, r = x
            j, h = self.rng.integers(self.n, size=2)
            f = int(self.rng.integers(6))
            if not fixed and f < 4:
                bit = 1 << int(p[j])
                if f & 1:
                    a ^= bit
                if f & 2 or f == 0:
                    r ^= bit
            if j != h and (fixed or f != 1):
                p = np.insert(np.delete(p, j), h, p[j])
            return p, a, r

        x = plan
        if mode in (1, 4):
            for _ in range(steps):
                x = move(x)
        v = self.evaluate(x, d)
        if mode in (2, 3):
            best, bv = x, v
            temp = max(.01, .05*v)
            length = min(600, steps)
            rate = .025**(1/max(1, length))
            for _ in range(length):
                q = move(x)
                e = self.evaluate(q, d)
                if e < v or self.rng.random() < math.exp(max(-500., (v-e)/temp)):
                    x, v = q, e
                if e < bv:
                    best, bv = q, e
                temp *= rate
            x, v = best, bv
        for _ in range(min(4, passes)):
            p, a, r = x
            _, _, av, rv = self.choices(x)
            best, bv = x, v
            for j in self.rng.permutation(self.n):
                i = int(p[j])
                reduced = np.delete(p, j)
                for f in range(1 if fixed else 4):
                    ai = self.staff[i, ((a >> i) & 1) ^ (f & 1)]
                    ri = self.room[i, ((r >> i) & 1) ^ (f >> 1)]
                    cases = np.flatnonzero((av[reduced] == ai) | (rv[reduced] == ri)).tolist()
                    cases.append(self.n-1)
                    for h in cases:
                        q = (np.insert(reduced, h, i), a ^ ((f & 1) << i), r ^ ((f >> 1) << i))
                        e = self.evaluate(q, d)
                        if e < bv - 1e-8:
                            best, bv = q, e
            if bv >= v - 1e-8:
                break
            x, v = best, bv
        return x

    def assignment_pool(self, seconds):
        # Solve a workload relaxation in resource configurations. These configurations
        # provide starting assignments; their costs do not replace schedule evaluation.
        tic = time.monotonic()
        try:
            import gurobipy as gp
            incidence = [np.flatnonzero(np.any(opts == k, axis=1))
                         for opts, count in ((self.staff,self.na), (self.room,self.nr))
                         for k in range(count)]
            if any(len(ids)>14 for ids in incidence) or sum(1<<len(ids) for ids in incidence)>24000:
                return []
            d = self.sample(min(2048, self.S))
            min_release = np.maximum(0., self.beg[self.staff].min(axis=1))
            env = gp.Env(empty=True)
            env.setParam('OutputFlag', 0)
            env.start()
            with env, gp.Model(env=env) as m:
                grp = []
                cv = [[[] for _ in range(self.n)] for _ in range(2)]
                m.Params.Threads = 2
                m.Params.PoolSearchMode = 2
                m.Params.PoolSolutions = 72
                m.Params.PoolGap = .4
                for h, ids in enumerate(incidence):
                    if time.monotonic()-tic > seconds*.5:
                        return []
                    a = h < self.na
                    k = h if a else h-self.na
                    if not a:
                        ids = ids[np.argsort(-min_release[ids])]
                    entries = []
                    for mask in range(1<<len(ids)):
                        chosen = [int(i) for j, i in enumerate(ids) if (mask>>j)&1]
                        cost = 0.
                        if chosen:
                            if a:
                                if self.call[k]:
                                    cost = self.ac[k]
                                else:
                                    c = d[chosen].sum(axis=0)+max(0.,self.beg[k])-self.end[k]
                                    cost = np.maximum(0.,c).mean()*self.ao[k]
                            else:
                                partial = np.cumsum(d[chosen],axis=0)
                                c = (partial + min_release[chosen,None]).max(axis=0)-self.rend
                                cost = self.rc[k]+np.maximum(0.,c).mean()*self.ro[k]
                        var = m.addVar(vtype=gp.GRB.BINARY,obj=float(cost))
                        entries.append((var, chosen))
                        for i in chosen:
                            cv[0 if a else 1][i].append(var)
                    m.addConstr(gp.quicksum(v for v,_ in entries)==1)
                    grp.append(entries)
                for family in cv:
                    for terms in family:
                        m.addConstr(gp.quicksum(terms)==1)
                m.Params.TimeLimit = max(.2, seconds-(time.monotonic()-tic))
                m.optimize()
                answer = []
                for s in range(m.SolCount):
                    m.Params.SolutionNumber = s
                    ab, rb = 0, 0
                    for h, group in enumerate(grp):
                        if h < self.na:
                            for v, chosen in group:
                                if v.PoolNX > .5:
                                    for i in chosen:
                                        ab |= (int(self.staff[i,0]!=h)<<i)
                                    break
                        else:
                            k = h-self.na
                            for v, chosen in group:
                                if v.PoolNX > .5:
                                    for i in chosen:
                                        rb |= (int(self.room[i,0]!=k)<<i)
                                    break
                    answer.append((ab, rb))
                return list(dict.fromkeys(answer))
        except Exception:
            return []

    def optimize(self, deadline):
        rng = self.rng
        n = self.n
        batch = {k: self.sample(k) for k in (48, 128, 384, 1280, 4096)}
        for j in range(12):
            if time.monotonic() >= deadline:
                return
            p = self.init_plan() if j else self.best
            q = self.improve(p, batch[48], 2, 16, 1700)
            self.record(q)
        if self.best_score < self.exported_score-1e-8:
            self.write()
        pool = []
        left = deadline-time.monotonic()
        if left>35:
            pool = self.assignment_pool(min(23., left*.08))
        i = 0
        strong = 0
        last_exact = -math.inf
        exact_polished = set()
        search_start = time.monotonic()
        total = max(1., deadline-search_start)
        while time.monotonic() < deadline:
            now = time.monotonic()
            left = deadline-now
            progress = min(1., (now-search_start)/total)
            if self.best_score < self.exported_score-1e-8 and now-self.last_export>22:
                self.write()
            if left < min(6., .055*total) and self.native is not None:
                for _ in range(4):
                    if time.monotonic() >= deadline:
                        break
                    q = self.improve(self.best, self.dur, 0, 4, 0)
                    if self.record(q) is None:
                        break
                return
            if i % 21 == 0 and self.native is not None and left>4 and now-last_exact>1.0:
                key = self.key(self.best)
                if key not in exact_polished:
                    exact_polished.add(key)
                    q = self.improve(self.best, self.dur, 0, 3, 0)
                    self.record(q)
                    last_exact = time.monotonic()
            if i%29 == 28:
                k = (48,128,384,1280,4096)[(i//29)%5]
                batch[k] = self.sample(k)
            u = rng.random()
            if len(pool) and i%4==0 and i//4 < 2*len(pool):
                l = (i//4)%len(pool)
                seed_plan = self.init_plan(*pool[l])
                p = self.improve(seed_plan, batch[48], 3, 10, 2200)
                self.record(p)
                mode, steps = 2, 1200
            else:
                arc = self.archive
                if u<.4:
                    p = self.best if u<.23 else arc[int(rng.integers(min(9,len(arc))))][2]
                elif u<.71:
                    p = arc[int((rng.random()**1.65)*len(arc))][2]
                elif u<.88:
                    p = self.mix(arc[int(rng.integers(min(18,len(arc))))][2],
                                 arc[int(rng.integers(len(arc)))][2])
                else:
                    p = self.init_plan()
                draw = rng.random()
                if draw<.38 or u>.71:
                    mode, steps = 2, int(rng.integers(1100,4400))
                elif draw<.75:
                    mode, steps = 1, int(rng.integers(1,8))
                elif draw<.90:
                    mode, steps = 3, int(rng.integers(700,2500))
                else:
                    mode, steps = 4, int(rng.integers(1,6))
            w = rng.random()
            if w<.24 and progress<.88:
                k = 48
            elif w<.61:
                k = 128
            elif w<.89:
                k = 384
            elif w<.985 or self.native is None:
                k = 1280
            else:
                k = 4096
            if self.native is None:
                k = min(384, k)
            if left<2:
                steps = min(steps,400)
            q = self.improve(p, batch[k], mode, 16 if left>3 else 3, steps)
            v = self.record(q)
            if (v is not None and left>3 and self.native is not None and
                    (v < self.best_score*1.012 or (i%11==0 and v<self.best_score*1.08))):
                k2 = 1280 if strong%3 else 4096
                strong += 1
                q = self.improve(q, batch[k2], 0, 6, 0)
                self.record(q)
            i += 1


def main():
    problem = Problem(sys.argv[1], sys.argv[2])
    reserve = min(16., max(2.5, SECONDS*.035))
    deadline = START + SECONDS - reserve
    # Persist a valid export before optional optimization or native compilation.
    for seed in [problem.init_plan(0, 0)] + [problem.init_plan() for _ in range(11)]:
        problem.record(seed)
    problem.write()
    with tempfile.TemporaryDirectory(prefix='surgery_local_') as directory:
        if deadline-time.monotonic()>8:
            problem.native = load_accelerator(directory, min(6., (deadline-time.monotonic())*.22))
        if time.monotonic()<deadline:
            problem.optimize(deadline)
        if problem.best_score < problem.exported_score-1e-8:
            problem.write()


if __name__ == '__main__':
    main()
