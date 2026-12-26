import Submission
open WholeReference
noncomputable section
open scoped BigOperators
open RenewalMaintenance
theorem stateEq {p : WholeReference.Parameter} (d : WholeReference.Input p) (w : Severity p)
    (a : Strategic p) (c : C p) (m : Bool) (n : Nat) :
    Benchmark.state d w a c m n = RenewalMaintenance.cond d w a c m n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Benchmark.state,RenewalMaintenance.cond,ih]
theorem generalReset {q : General.Spec} (d : General.Data q) (w : Severity q.grid)
    (s : General.Strategy q) (h : General.Scene q) (c : C q.grid) (n : Nat)
    (hact : General.active d s c n = some d.reset) :
    General.path d w s h (n+1) c = d.renew c h n := by simp [General.path,hact]
theorem scenarioCosts {q : General.Spec} (d : General.Data q) (w : Severity q.grid)
    (s : General.Strategy q) (h : General.Scene q) :
    General.charge d w s h = General.scenarioCost d w s h := by
  simp [General.scenarioCost,General.penalties,General.charge,Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro n _
  cases hact : General.active d s c n.val <;> simp [hact]
#print axioms scenarioCosts
#print axioms generalReset
#print axioms stateEq
end
