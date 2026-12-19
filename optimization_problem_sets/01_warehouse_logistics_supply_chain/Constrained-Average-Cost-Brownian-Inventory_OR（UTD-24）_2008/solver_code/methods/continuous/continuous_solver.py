"""Solve one joint bounded-inventory Brownian control instance from its JSON inputs."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile


def decimal_text(fraction):
    with localcontext() as ctx:
        ctx.prec = len(str(abs(fraction.numerator))) + len(str(fraction.denominator)) + 5
        value = Decimal(fraction.numerator)/Decimal(fraction.denominator)
    if Fraction(value) != fraction:
        raise ValueError('Policy coordinate does not have a finite decimal expansion')
    return format(value,'f')


def serialize(result):
    # Exact q/Q/S are genuine JSON numbers. Converting them to binary64 could
    # place a terminal digit just outside a binding inventory or impulse cap.
    pieces = []
    for key,value in result.items():
        if key == 'variables':
            body = '{'+', '.join(json.dumps(k)+': '+decimal_text(Fraction(v)) for k,v in value.items())+'}'
        else:
            body = json.dumps(value,indent=2,allow_nan=False)
        pieces.append('  '+json.dumps(key)+': '+body)
    return '{\n'+',\n'.join(pieces)+'\n}\n'


def worker(instance,validate):
    from band_math.solve import inputs, solve
    raw = instance.read_bytes()
    def reject(token):
        raise ValueError(f'Invalid JSON number {token}')
    data = json.loads(raw.decode('utf-8-sig'),parse_float=Decimal,parse_constant=reject)
    inputs(data)
    header = {'instance_id':data.get('metadata',{}).get('instance_id',instance.stem),
              'instance_sha256':hashlib.sha256(raw).hexdigest()}
    if validate:
        return header | {'status':'VALIDATED','objective_value':None,'variables':{},'error':None}
    answer = solve(data)
    status = 'OPTIMAL' if answer['global_optimum_proved'] else 'EPSILON_OPTIMAL'
    return header | {'status':status,'variables':answer['reference_policy'],
                     'method':'Section 7 active sets, high-precision root refinement and a rigorous interval certificate',
                     **answer, 'error':None}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--instance',type=Path,required=True)
    cli.add_argument('--output',type=Path)
    cli.add_argument('--time-limit',type=float,default=3600)
    cli.add_argument('--validate-only',action='store_true')
    cli.add_argument('--worker',action='store_true',help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.worker:
        try:
            sys.stdout.write(serialize(worker(args.instance,args.validate_only)))
            return 0
        except (ValueError,KeyError,ArithmeticError,ImportError,OSError) as e:
            sys.stdout.write(serialize({'status':'ERROR','variables':{},'objective_value':None,
                                        'error':f'{type(e).__name__}: {e}'}))
            return 1
    if not math.isfinite(args.time_limit) or args.time_limit < 0:
        cli.error('--time-limit must be finite and nonnegative')
    cmd = [sys.executable,'-B',str(Path(__file__).resolve()),'--worker','--instance',str(args.instance)]
    if args.validate_only:
        cmd.append('--validate-only')
    try:
        process = subprocess.run(cmd,stdout=subprocess.PIPE,timeout=args.time_limit)
        payload,code = process.stdout,process.returncode
    except subprocess.TimeoutExpired:
        payload = serialize({'status':'TIME_LIMIT','variables':{},'objective_value':None,
                             'error':'Time limit reached before certification completed'}).encode()
        code = 2
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        with NamedTemporaryFile('wb', dir=args.output.parent, delete=False) as stream:
            staged = Path(stream.name)
            stream.write(payload)
        staged.replace(args.output)
    else:
        sys.stdout.buffer.write(payload)
    return code


if __name__ == '__main__':
    sys.exit(main())
