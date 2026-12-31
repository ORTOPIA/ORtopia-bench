"""Regrouping lines must preserve both feasible rows and conditional costs."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_grid_envelopes as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_ALIASES = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let cc := fun a : ℂ => Complex.mk a.re (-a.im);
    let mag := fun a : ℂ => a.re^2+a.im^2;
    @rows@
  observe := fun _ x => x
  value := fun d x =>
    (∑ g, (d.quadratic g*(x.generation g).re^2 + d.linear g*(x.generation g).re)) +
    (∑ i, if d.leafLine i = none then
      ∑ g, if d.generatorBus g = i then d.fixed g else 0 else 0) +
    (∑ i, ∑ e, if d.leafLine i = some e then
      ∑ g, if d.generatorBus g = i then d.fixed g * (if x.useLine e then 1 else 0) else 0 else 0)
  sense := .min
"""
# Direct formulas in a deliberately different order, independent of a generated AST.
_ROWS = (
    """∀ e (s : Bool), let w := x.weight e s;
       (∀ a b c, w a b c ≥ 0) ∧ (∑ a, ∑ b, ∑ c, w a b c) = (if x.useLine e then 1 else 0)""",
    """∀ i, d.reference i = true → x.angle i = 0""",
    """∀ e, let a := d.angle e false;
           let b := d.angle e true;
           let r := (x.product e).re;
           let s := (x.product e).im;
           Real.sin a/Real.cos a*r ≤ s ∧ s ≤ Real.sin b/Real.cos b*r""",
    """∀ e (s : Bool), mag (x.flow e s) ≤ d.rating e^2*(if x.useLine e then (1:ℝ) else 0)^2""",
    """∀ g, (d.lowG g).re ≤ (x.generation g).re ∧ (x.generation g).re ≤ (d.highG g).re ∧
         (d.lowG g).im ≤ (x.generation g).im ∧ (x.generation g).im ≤ (d.highG g).im""",
    """∀ i, let lo := d.voltage i false;
           let hi := d.voltage i true;
           let v := x.voltage i;
           v > 0 ∧ lo ≤ v ∧ v ≤ hi ∧ v^2 ≤ x.square i ∧ x.square i ≤ (lo+hi)*v-lo*hi""",
    """∀ i, (∑ g, if d.generatorBus g = i then x.generation g else 0) - d.demand i -
          cc (d.shunt i) * (x.square i:ℂ) = ∑ e,
            ((if d.fromBus e = i then x.flow e false else 0) + (if d.toBus e = i then x.flow e true else 0))""",
    """∀ e, let t := x.angleDiff e;
           let b : ℝ := if x.useLine e then 1 else 0;
           t = x.angle (d.fromBus e) - x.angle (d.toBus e) ∧
           d.angle e false*b-d.bigM*(1-b) ≤ t ∧ t ≤ d.angle e true*b+d.bigM*(1-b)""",
    """∀ e (s : Bool), let i := if s = false then d.fromBus e else d.toBus e;
             let lo := d.voltage i false;
             let hi := d.voltage i true;
             let b : ℝ := if x.useLine e then 1 else 0;
             let g := x.gatedSquare e s;
             x.square i-(1-b)*hi^2 ≤ g ∧ g ≤ x.square i-(1-b)*lo^2 ∧ lo^2*b ≤ g ∧ g ≤ hi^2*b""",
    """∀ e, let a := d.admittance e;
           let t := d.tap e;
           let w := x.product e;
           x.flow e false = (cc (a+d.charging e false)/(mag t:ℂ))*(x.gatedSquare e false:ℂ)-cc a*w/t ∧
           x.flow e true = cc (a+d.charging e true)*(x.gatedSquare e true:ℂ)-cc a*cc w/cc t""",
    """∀ e, let a := d.angle e false;
           let b := d.angle e true;
           let u := max |a| |b|;
           let slope := (Real.cos b-Real.cos a)/(b-a);
           let curve := (1-Real.cos u)/u^2;
           let c := x.trig e false;
           let t := x.angleDiff e;
           let k : ℝ := if x.useLine e then 1 else 0;
           min (Real.cos a) (Real.cos b)*k ≤ c ∧
           c ≤ (if a ≤ 0 ∧ 0 ≤ b then 1 else max (Real.cos a) (Real.cos b))*k ∧
           slope*t-c ≤ (slope*a-Real.cos a)*k+|slope| * d.bigM*(1-k) ∧
           c ≤ k-curve*t^2+curve*d.bigM^2*(1-k)""",
    """∀ e, let a := d.angle e false;
           let b := d.angle e true;
           let u := max |a| |b| / 2;
           let c := Real.cos u;
           let q := (Real.sin b-Real.sin a)/(b-a);
           let s := x.trig e true;
           let t := x.angleDiff e;
           let k : ℝ := if x.useLine e then 1 else 0;
           let m := (Real.sin u-c*u)*k+c*d.bigM*(1-k);
           Real.sin a*k ≤ s ∧ s ≤ Real.sin b*k ∧ (b ≥ 0 → s-c*t ≤ m) ∧ (a ≤ 0 → -s+c*t ≤ m) ∧
           (b ≤ 0 → s-q*t ≤ (Real.sin a-q*a)*k+q*d.bigM*(1-k)) ∧
           (a ≥ 0 → -s+q*t ≤ (q*a-Real.sin a)*k+q*d.bigM*(1-k))""",
    """∀ e (s : Bool), let a := d.angle e false;
             let b := d.angle e true;
             let f := fun h : Bool => if s then (if h then Real.sin b else Real.sin a)
               else if h then (if a ≤ 0 ∧ 0 ≤ b then 1 else max (Real.cos a) (Real.cos b))
               else min (Real.cos a) (Real.cos b);
             (if s then (x.product e).im else (x.product e).re) =
               (∑ i, ∑ j, ∑ h, (d.voltage (d.fromBus e) i*d.voltage (d.toBus e) j*f h)*x.weight e s i j h) ∧
             x.trig e s = ∑ i, ∑ j, ∑ h, f h*x.weight e s i j h""",
    """∀ e (s : Bool), let i := d.fromBus e;
             let j := d.toBus e;
             let w := x.weight e s;
             let k := 1-(if x.useLine e then (1:ℝ) else 0);
             let l := ∑ a, ∑ b, ∑ c, d.voltage i a*w a b c;
             let r := ∑ a, ∑ b, ∑ c, d.voltage j b*w a b c;
             l+k*d.voltage i false ≤ x.voltage i ∧ x.voltage i ≤ l+k*d.voltage i true ∧
             r+k*d.voltage j false ≤ x.voltage j ∧ x.voltage j ≤ r+k*d.voltage j true""",
    """∀ e, (∑ a, ∑ b, (d.voltage (d.fromBus e) a*d.voltage (d.toBus e) b)*
         (x.weight e false a b false+x.weight e false a b true-
          x.weight e true a b false-x.weight e true a b true)) = 0""",
    """∀ e, let v := d.voltage (d.fromBus e);
           let w := d.voltage (d.toBus e);
           let r := v false+v true;
           let s := w false+w true;
           let p := (d.angle e false + d.angle e true)/2;
           let u := Real.cos (d.angle e true/2 - d.angle e false/2);
           let t := r*s*(Real.cos p*(x.product e).re+Real.sin p*(x.product e).im);
           let k : ℝ := if x.useLine e then 1 else 0;
           t-w true*u*r*x.gatedSquare e false-v true*u*s*x.gatedSquare e true ≥
             v true*w true*u*(v false*w false-v true*w true)*k ∧
           t-w false*u*r*x.gatedSquare e false-v false*u*s*x.gatedSquare e true ≥
             v false*w false*u*(v true*w true-v false*w false)*k""",
    """∀ e, let i := d.fromBus e;
           let t := mag (d.tap e);
           let k : ℝ := if x.useLine e then 1 else 0;
           0 ≤ x.current e ∧ x.current e ≤ t*d.rating e^2/(d.voltage i false)^2*k ∧
           mag (x.flow e false) ≤ x.square i/t*x.current e""",
    """∀ e, let t := d.tap e;
           let a := d.admittance e;
           let y := d.charging e false;
           let w := x.product e;
           let v := x.gatedSquare e false;
           let f := x.flow e false;
           x.current e = mag a*(v/mag t+x.gatedSquare e true-2*(t.re*w.re+t.im*w.im)/mag t) -
             mag y/mag t*v + 2*(y.re*f.re-y.im*f.im)""",
)


def _hint(rows):
    return {"raw_type": "(GPlan p)", "observe": "x", "feasible": " ∧ ".join(f"({r})" for r in rows)}


class GridTests(unittest.TestCase):
    def test_permutation_and_isolation(self):
        ref = "def voltageCuts def trigEnvelopes def corners def line def trigBound d.leafLine"
        self.assertTrue(strategy.applicable(ref, _hint(_ROWS)))
        self.assertFalse(strategy.applicable(ref, _hint(_ROWS[:-1])))
        self.assertFalse(strategy.applicable(ref, _hint(_ROWS[:-1] + (_ROWS[0],))))
        self.assertFalse(strategy.applicable(ref, dict(_hint(_ROWS), observe="x.1")))
        proof = strategy.source(ref, _hint(_ROWS))
        self.assertNotEqual(proof, strategy.source(ref, _hint(reversed(_ROWS))))
        self.assertNotIn("#exit", strategy.source(ref, _hint([_ROWS[0] + " #exit", *_ROWS[1:]])))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_equivalence(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "AC-Transmission-Line-Switching_IJOC(UTD-24)_2026")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0026", LEAN, folder, core)
            for name, rows, sub, expected in (
                ("reordered", _ROWS, _ALIASES, "equivalent"),
                ("cost", _ROWS, _ALIASES.replace("d.linear g", "(1+d.linear g)"), "unknown"),
                ("bound", tuple(r.replace("v > 0", "v > 1") for r in _ROWS), _ALIASES, "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window(), proof_limits.attempt_window(45):
                    hint = _hint(rows)
                    proof = strategy.source(ref, hint)
                    src = solver_search._header(header + sub.replace("@rows@", hint["feasible"]), strategy.IMPORTS)
                    self.assertEqual(kernel._proof_result(compiler, core, src + proof, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
