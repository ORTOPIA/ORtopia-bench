"""Single-bus dispatch with one responding generator and equiprobable outages."""
import argparse
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path
import random
import re
import sys
from xml.etree import ElementTree as ET
from zipfile import ZipFile

FORM = 'single_bus_sparse_outage_grid_v1'
REAL = 'P0210-ERCO-20250617-PEAK'
LARGE = 'H002'
SEED = 189303402


def generate(seed=SEED, scale='large', *, size=None):
    """Return the standalone JSON instance and an empty attachment map."""
    if scale == 'fixed':
        return dict(demand=1, upper=[1, 1, .25], linear=[0, 0, 2],
                    quadratic=[1, 1, 1], responder=2, outages=[0],
                    shortage_linear=3, shortage_quadratic=10), {}
    n, count = {'small': (3, 1), 'medium': (10000, 2), 'large': (50000, 2048)}[scale]
    if size is not None:
        n = int(size)
        if n < 3:
            raise ValueError('Need at least three generators')
        count = min(count, n-1)
    rng = random.Random(seed)
    # Binary fractions make the demand and the coefficient arrays reproducible.
    upper = [rng.randint(8, 128)/64 for _ in range(n)]
    linear = [rng.randint(24, 256)/64 for _ in range(n)]
    quadratic = [rng.randint(8, 128)/64 for _ in range(n)]
    r = n-1
    upper[r], linear[r] = .625, 3.5
    return dict(problem='P0210', scale=scale, seed=seed, dispatch_formulation=FORM,
                demand=sum(upper)*.75, upper=upper, linear=linear, quadratic=quadratic,
                responder=r, outages=sorted(rng.sample(range(n-1), count)),
                shortage_linear=3*count, shortage_quadratic=10*count), {}


def checked_bytes(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'Unexpected source file: {path}')
    return data


def erco(source):
    """Use the June operating inventory and actual June 17 hourly ERCO demand."""
    inv_sha = 'f4e91810d2cfe8c94c94b6d94bfd524f1a00d7881e870dd1f0d4a833a8e0dbfe'
    load_sha = 'fac4bb991dfa1dab3b4b35300ccab54ac99be13a40ce91954db8ddafb2816242'
    book = checked_bytes(source/'eia-june-2025-generator-inventory.xlsx', inv_sha)
    raw = gzip.decompress((source/'eia930-2025h1.csv.gz').read_bytes())
    if hashlib.sha256(raw).hexdigest() != load_sha:
        raise ValueError('Unexpected EIA-930 source')
    loads = [(int(z['Demand (MW)']), z['UTC Time at End of Hour']) for z in
             csv.DictReader(io.StringIO(raw.decode('utf-8-sig')))
             if z['Balancing Authority'] == 'ERCO' and z['Data Date'] == '06/17/2025']
    if len(loads) != 24:
        raise ValueError('Incomplete operating day')
    demand, hour = max(loads)
    ns = '{http://schemas.openxmlformats.org/spreadsheetml/2006/main}'
    units = []
    with ZipFile(io.BytesIO(book)) as archive:
        strings = [''.join(n.itertext()).strip() for n in
                   ET.fromstring(archive.read('xl/sharedStrings.xml')).findall(ns+'si')]
        for _, row in ET.iterparse(archive.open('xl/worksheets/sheet1.xml')):
            if row.tag != ns+'row':
                continue
            v = {}
            for cell in row.findall(ns+'c'):
                column = re.sub(r'\d+', '', cell.get('r'))
                val = cell.findtext(ns+'v', '')
                v[column] = strings[int(val)] if cell.get('t') == 's' else val
            row.clear()
            if v.get('I') != 'ERCO' or v.get('W') != '(OP) Operating':
                continue
            if v.get('Q') == 'MWH' or 'Batteries' in v.get('P', ''):
                continue
            cap = float(v.get('N') or 0)
            if cap > 0:
                units.append((int(v['C']), v['K'], v['Q'], v['R'], cap))
    units.sort()
    if len({u[:2] for u in units}) != len(units):
        raise ValueError('Duplicate generator identity')
    upper = [u[-1] for u in units]
    if sum(upper) < demand:
        raise ValueError('Insufficient summer capacity')
    r = max((i for i, u in enumerate(units) if u[2:4] == ('NG', 'CT')), key=upper.__getitem__)
    outages = [i for i, cap in enumerate(upper) if i != r and cap >= 100]
    # Prices are benchmark assumptions. The inventory provides no cost curves.
    price = {'SUN': 1, 'WND': 1, 'WAT': 2, 'NUC': 5, 'SUB': 22, 'BIT': 22, 'NG': 32}
    return dict(problem='P0210', scale='real', instance_id=REAL, dispatch_formulation=FORM,
                demand=demand, upper=upper, linear=[price.get(u[2], 40) for u in units],
                quadratic=[round(10/c, 12) for c in upper], responder=r, outages=outages,
                shortage_linear=6000, shortage_quadratic=10,
                source=dict(inventory='https://www.eia.gov/electricity/data/eia860m/archive/xls/june_generator2025.xlsx',
                            inventory_sha256=inv_sha, demand='https://www.eia.gov/electricity/gridmonitor/sixMonthFiles/EIA930_BALANCE_2025_Jan_Jun.csv',
                            demand_sha256=load_sha, peak_hour_ending_utc=hour,
                            units='MW', balancing_authority='ERCO',
                            assumptions='Summer capacity as upper bound. Synthetic costs. Largest gas combustion turbine responds. Outages of other units >=100 MW.',
                            columns=['plant_id', 'generator_id', 'fuel', 'prime_mover', 'net_summer_mw'],
                            units_in_order=units))


def generate_fixed(seed=None, scale='fixed'):
    if scale != 'fixed':
        raise ValueError('Expected the demonstration scale')
    return generate(seed, 'fixed')


def main():
    # Keep the repository's batch and numbered-case protocol for synthetic draws.
    if any(arg.split('=')[0] in ('--suite', '--case') or arg in
           ('all', '--scale=all', '--tier=all', '--level=all') for arg in sys.argv[1:]):
        from types import SimpleNamespace
        sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'tools/generators'))
        import structured
        return structured.main(SimpleNamespace(PROBLEM='P0210', __file__=__file__,
                                              generate=generate, RETIRED_OPTIONS={}))
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--scale', '--tier', '--level', choices=['fixed', 'small', 'medium', 'large', 'real'], default='large')
    p.add_argument('--seed', type=int, default=SEED)
    p.add_argument('--size', type=int)
    p.add_argument('--source', type=Path, help='Directory with the two EIA source files for real')
    p.add_argument('--out', '--output', '--output-dir', type=Path, required=True)
    args = p.parse_args()
    if args.seed < 0:
        p.error('--seed must be nonnegative')
    if args.scale == 'real' and not args.source:
        p.error('--source is required for real')
    data = erco(args.source) if args.scale == 'real' else generate(args.seed, args.scale, size=args.size)[0]
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out/'instance.json').open('x', encoding='utf-8', newline='\n') as f:
        json.dump(data, f, separators=(',', ':'), allow_nan=False)
        f.write('\n')


if __name__ == '__main__':
    main()
