"""Regression checks for P0001 and P0210. No optimizer or license required."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
INDEX = json.loads((ROOT / 'tools/generators/problem_index.json').read_bytes())
CLINIC = ROOT / INDEX['P0001']
POWER = ROOT / INDEX['P0210']
REAL = 'P0001-RFID-three-station-consecutive-clinic-days'


class ClinicTest(unittest.TestCase):
    def check(self, tier, packet, accepted):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'solution.json'
            path.write_text(json.dumps(packet), encoding='utf-8')
            run = subprocess.run([sys.executable, '-B', CLINIC / 'solver_code/check_feasibility.py',
                                  '--strict', '--scale', tier, '--solution', path],
                                 capture_output=True)
        self.assertEqual(run.returncode, 0 if accepted else 1, (run.stdout, run.stderr))
        report = json.loads(run.stdout)
        self.assertTrue(report['instance_matched'])
        self.assertIs(report['passed'], accepted)
        return report

    def test_same_roster_has_one_cost(self):
        packet = json.loads((CLINIC / 'solutions/real' / REAL / 'optimal_solution.json').read_bytes())
        d = packet['decisions']
        for p in (packet, {'decisions': {'appointments': d['a']}}):
            report = self.check('real', p, True)
            self.assertAlmostEqual(report['verified_objective'], 1711 / 6)
        first, second = d['scenarios'][:2]
        self.assertEqual(first['f'][1], 30)
        first['f'][1] = 33
        first['O'][1] += 3
        self.assertEqual(self.check('real', packet, False)['reason'], 'finish')
        first['f'][1] = 30
        first['O'][1] -= 3
        second['s'][-1][-1] += 3
        for k in ('W', 'I'):
            second[k][-1] += 3
        self.assertEqual(self.check('real', packet, False)['reason'], 's')

    def test_large_requires_only_336_appointments(self):
        packet = json.loads((CLINIC / 'solution_template.json').read_bytes())
        block = packet['decisions']
        block['appointments'] = [[0] * 4 for _ in range(84)]
        self.assertTrue(self.check('large', packet, True)['objective_verified'])
        for field in ('starts', 'finish'):
            self.check('large', {'decisions': {**block, field: []}}, False)


class DispatchTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location('outage_grid', POWER / 'solver_code/outage_grid.py')
        cls.module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.module)

    def check(self, **changes):
        data = dict(upper=[1, 1, 1], quadratic=[1, 1, 1], linear=[0, 0, 0], demand=2,
                    shortage_quadratic=10, shortage_linear=3, responder=2, outages=[0, 1])
        plan = dict(base=[1, 1, 0], delta=[1, .5], shortage=[0, .5])
        return self.module.outage_check(data, {'decisions': {**plan, **changes}})

    def test_mean_penalty_and_signed_response(self):
        self.assertEqual(self.check()['objective_recomputed'], 4)
        self.assertTrue(self.check(base=[1, .5, .5], delta=[-.5, .5], shortage=[1.5, 0])['passed'])

    def test_incomplete_or_infeasible(self):
        for bad in (dict(delta=[1]), dict(base=[1, 0, 0]), dict(delta=[1, 1]),
                    dict(shortage=[float('nan'), .5]), dict(delta=[1.1, .5], shortage=[-.1, .5]),
                    dict(base=[1, .5, .5], delta=[1, .5], shortage=[0, 0])):
            with self.subTest(bad=bad):
                self.assertFalse(self.check(**bad)['passed'])


if __name__ == '__main__':
    unittest.main()
