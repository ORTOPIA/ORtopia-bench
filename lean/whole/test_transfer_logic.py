"""Exercise logical and index transport on the actual Lean implementation."""
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import whole_support as lean

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

POSITIVE = """
theorem guardCurry (P Q R : Prop) : ((P ∧ Q) → R) ↔ (Q → P → R) := by
  constructor <;> intro h <;> ortopia_from h

theorem indexSwap (n : Nat) (P Q : Fin n → Prop) (R : Fin n → Fin n → Prop) :
  (∀ i j, P i → Q j → R i j) ↔ (∀ j i, Q j ∧ P i → R i j) := by
  constructor <;> intro h <;> ortopia_from h

theorem indexDependent (P : ∀ n : Nat, Fin n → Bool → Prop) :
  (∀ n i b, P n i b) ↔ (∀ b n i, P n i b) := by
  constructor <;> intro h <;> ortopia_from h

theorem insideWitness (P Q R : Nat → Prop) :
  (∃ i, (P i ∧ Q i) ∨ R i) ↔ (∃ i, R i ∨ (Q i ∧ P i)) := by
  constructor <;> intro h <;> ortopia_from h

theorem orRearrange (P Q R : Prop) : (P ∨ Q ∨ R) ↔ ((R ∨ P) ∨ Q) := by
  constructor <;> intro h <;> ortopia_from h

theorem indexBound (n : Nat) (P : Nat → Prop) :
  (∀ i : Fin n, P i.val) ↔ (∀ i, i < n → P i) := by
  constructor <;> intro h <;> ortopia_from h

theorem indexBoundGuard (n : Nat) (P Q : Nat → Prop) :
  (∀ i : Fin n, Q i.val → P i.val) ↔ (∀ i, Q i ∧ i < n → P i) := by
  constructor <;> intro h <;> ortopia_from h

open Lean Elab Tactic
elab "test_depth" : tactic => do throwMaxRecDepthAt (← getRef)

theorem depthRecovery (P : Prop) (h : P) : P := by
  first
  | ortopia_try 50000 => test_depth
  | exact h

-- Looking up equality must not project operands from atomic propositions.
theorem bareAtom (P : Prop) (h : P) (x y : Nat) (he : x = y) : y = x := by
  first
  | ortopia_try 10000 => ortopia_from h
  | exact he.symm

#print axioms bareAtom
#print axioms guardCurry
#print axioms indexSwap
#print axioms indexDependent
#print axioms insideWitness
#print axioms orRearrange
#print axioms depthRecovery
#print axioms indexBound
#print axioms indexBoundGuard
"""

NEGATIVE = (
    "(P Q R : Prop) (h : P ∧ Q → R) : P → R",
    "(P Q R : Prop) (h : P ∨ Q) : Q ∨ R",
    "(P Q : Nat → Prop) (h : (∃ i, P i) ∧ (∃ i, Q i)) : ∃ i, P i ∧ Q i",
    "(n : Nat) (P : Nat → Prop) (h : ∀ i : Fin n, P i.val) : ∀ i, i ≤ n → P i",
    "(n : Nat) (P : Fin n → Fin n → Prop) (h : ∀ i, P i i) : ∀ i j, P i j",
)


@unittest.skipUnless(LEAN, "requires Lean 4.8")
class TransferLogicTests(unittest.TestCase):
    def check(self, source):
        tactics = (HERE / "GraphTransfer.lean").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            return lean.run_lean(LEAN, tmp, ["--stdin"], tactics + "\n" + source)

    def test_bidirectional_logic_and_local_depth(self):
        output = self.check(POSITIVE)
        self.assertNotIn("PANIC", output)
        names = [line.split()[1] for line in POSITIVE.splitlines() if line.startswith("theorem ")]
        lean.audit(output, names)
        for name in names:
            self.assertIn(f"'{name}' does not depend on any axioms", output)

    def test_guards_branches_bounds_and_witnesses_are_not_interchangeable(self):
        source = "".join(f"example {claim} := by ortopia_from h\n" for claim in NEGATIVE)
        with self.assertRaises(ValueError) as error:
            self.check(source)
        self.assertEqual(str(error.exception).count("error: no matching constraint"), len(NEGATIVE))
