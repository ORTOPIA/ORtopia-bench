"""P0476 registered large-instance feasibility checks."""

import numpy as np

def wave_flags(x,phase,red,period,count,light):
    """Exact integer-coordinate replay of Table 1, with distances measured upstream."""
    s=phase.astype('i8');red=red.astype('i8');T=period.astype('i8');count=count.astype('i8')
    D=light-x;A=20*count;B=3*T-2*count  # q-wave magnitude A/B, equations (1), (15).
    upstream=D>0
    # r..t_s: partition the queue at the discharge front. After t_s the
    # departure wave closes the discharge polygon at the stop line.
    jam=upstream&(D*B<A*s)&(D>5*(s-red))
    discharge=upstream&(D<5*(s-red))&((D+10*s)*(5*B-A)<5*red*(A+10*B))
    return jam,discharge

def raw_wave_replay(d,a,ids,path,velocity):
    pos=np.zeros(len(ids),'i8');speed=np.zeros(len(ids),'i8');total=np.zeros(len(ids),'i8')
    jam_cells=dis_cells=0;mass_sensitive=0
    for k in range(d['periods']):
        pos+=2*speed;new=velocity[:,k].astype('i8')
        if np.any(pos!=path[:,k]) or np.any(new<0) or np.any(new>d['legal_speed']):raise ValueError('Bus dynamics or speed cap failed')
        jmass=np.zeros((len(ids),len(a['light'])),'i2');cmass=np.zeros_like(jmass)
        phase=(2*(k+1)+a['phase'][ids])%a['period'][ids]
        for scenario in range(4):
            j,c=wave_flags(pos[:,None],phase,a['red'][ids],a['period'][ids],a['count'][ids,:,scenario],a['light'])
            jmass+=j;cmass+=c
        jam=(jmass>=3).any(axis=1);dis=(cmass>=3).any(axis=1)
        if np.any(jam&(new!=0)) or np.any(dis&(new!=10)):raise ValueError('Raw four-atom chance implication failed')
        jam_cells+=int(jam.sum());dis_cells+=int(dis.sum());mass_sensitive+=int(np.count_nonzero(((jmass>0)&(jmass<4))|((cmass>0)&(cmass<4))))
        speed=new;ref=int(a['reference'][k]);total+=int(a['Q'][k])*((pos-ref)**2-ref**2)+int(a['R'][k])*speed**2
    if np.any(speed) or np.any(abs(pos-d['destination'])>=d['terminal_epsilon']):raise ValueError('Strict terminal bound failed')
    return total,dict(jam_cells=jam_cells,discharge_cells=dis_cells,partial_mass_cells=mass_sensitive)
