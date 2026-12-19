"""Rebuild the Brownian inputs and the finite grid of feasible stationary policies."""
import argparse
from decimal import Decimal
from fractions import Fraction
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEVELS = {'small':6, 'medium':23, 'large':105}
THRESHOLDS = {'small':100, 'medium':10_000, 'large':1_000_000}


def generate(seed, directory, case=None):
    spec=importlib.util.spec_from_file_location('brownian_original_generator',HERE/'solver_code/methods/design.py')
    base=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    for offset,(tier,ordinal,active) in enumerate(base.PLAN):
        if case is not None and case!=f'{tier}_{ordinal:02d}':
            continue
        row=base.build(tier,ordinal,active,seed+offset)
        M,u,d=(Fraction(str(row[name])) for name in ('M','u','d'))
        n=LEVELS[tier]
        N=sum(n if u*i+d*j<M*n else 1 if u*i+d*j==M*n else 0
              for i in range(1,n+1) for j in range(1,n+1))
        if min(2*N,N+1)<=THRESHOLDS[tier]:
            raise ValueError(f'The chosen grid does not meet the required size: {tier}')
        row['metadata'].update(size_axis='inventory control-band grid resolution',original_continuous_decisions=3)
        row['grid']={'levels':n, 'distinct_feasible_policies':N, 'occupation_variables':2*N,
                     'structural_equalities':N+1, 'matrix_nonzeros':4*N,
                     'strict_size_threshold':THRESHOLDS[tier],
                     'coordinates':'q=u*i/n, s=d*j/n (1<=i,j<=n); discard q+s>M; '
                                   'Delta=(M-q-s)*k/(n-1), 0<=k<n; use k=0 only if q+s=M; Q=q+Delta, S=Q+s'}
        target=(directory if case else directory/tier/f'I{ordinal:03d}')/'instance.json'
        target.parent.mkdir(parents=True,exist_ok=True)
        text=json.dumps(row,ensure_ascii=False,indent=2)
        # Fixed byte encoding reproduces the released raw SHA on every platform.
        target.write_bytes((text+'\n').replace('\n','\r\n').encode('utf8'))
    if case is not None and not any(f'{tier}_{index:02d}'==case for tier,index,_ in base.PLAN):
        raise ValueError(f'Unknown case {case}')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed',type=int,default=20260727)
    parser.add_argument('--case',help='For example small_01. Without this flag regenerate the full tier tree.')
    parser.add_argument('--output','--output-dir',type=Path,required=True)
    opts=parser.parse_args()
    generate(opts.seed,opts.output,opts.case)
