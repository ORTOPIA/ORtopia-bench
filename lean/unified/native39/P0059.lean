/- The clock in the public history is a waiting time. The kernel prices
   decisions at absolute times. The change of clocks is causal and invertible.
   It does not identify an infinite-horizon value with the limit of a recursion. -/
namespace Clock59
open WholeReference
noncomputable section
def absolute (wait : ℕ → ℝ) : ℕ → ℝ
  | 0 => wait 0
  | n+1 => absolute wait n + wait (n+1)

def intervals (time : ℕ → ℝ) : ℕ → ℝ
  | 0 => time 0
  | n+1 => time (n+1) - time n

theorem inverseClock (wait : ℕ → ℝ) :
    intervals (absolute wait) = wait ∧ absolute (intervals wait) = wait := by
  constructor
  · funext n
    cases n with
    | zero => rfl
    | succ n => simp [intervals,absolute]
  · funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [absolute, ih, intervals]; ring

theorem causalClock (u v : ℕ → ℝ) (n : ℕ) (h : ∀ j ≤ n, u j = v j) :
    absolute u n = absolute v n ∧ intervals u n = intervals v n := by
  induction n with
  | zero => exact ⟨h 0 le_rfl,h 0 le_rfl⟩
  | succ n ih =>
    obtain ⟨e,_⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    simp only [absolute,intervals,e,h (n+1) le_rfl,h n (Nat.le_succ n),and_self]

def readAbsolute {p : Parameter} (π : Plan p) : Plan p where
  probability := fun n h e a =>
    let δ : ℕ → ℝ := fun j => if hj : j < n then (h ⟨j,hj⟩).1.1 else e.1
    π.probability n (fun j => ((absolute δ j.val,(h j).1.2),(h j).2))
      (absolute δ n,e.2) a

-- Test all actions, not just the one used in the positive-probability witness.
theorem secondKernel (s t : ℝ) (h : Hist 0) (a : Action par) :
    (readAbsolute ((submitted par).observe d policy)).probability 1
      (first s) (t,(0,true)) a = policy 1 (request h s t) a := by
  rw [actualRequest]
  dsimp only [readAbsolute,submitted]
  congr 2
  all_goals simp [first,second,absolute,Fin.sum_univ_one,par,I,Fin.forall_fin_one,
    show ∀ j : I par, (0 : I par) = j from fun j => Subsingleton.elim _ _]
  · funext j
    congr 3
    funext i
    exact if_pos (Subsingleton.elim _ _)
  · funext i
    rw [if_pos (Subsingleton.elim _ _)]
end
end Clock59
#print axioms Clock59.inverseClock
#print axioms Clock59.causalClock
#print axioms Clock59.secondKernel
