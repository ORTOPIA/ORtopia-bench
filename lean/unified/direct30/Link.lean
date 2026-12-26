-- Rows and costs are checked separately. Both statements concern the actual
-- submitted raw decision, observation and objective, with no imported candidate.
def liveRows : Pilot.Finding (∀ (p : Parameter) (d : Input p), (model p).accepts d →
    ∀ x : Plan p, (submitted p).feasible d x ↔ rows d x) := by
  first
  | ortopia_try 640000 =>
    apply Pilot.Finding.equivalent
    intro p d hd x
    solve
    | exact rowGold d x hd
    | simpa only [submitted,true_and,and_true,and_self] using rowGold d x hd
    | simp only [submitted,true_and,and_true,and_self] <;> rfl
    | simp only [submitted,rows,true_and,and_true,and_self,and_assoc]
    | rw [← rowGold d x hd]
      simp only [submitted,{{row_defs}}true_and,and_true,and_self,and_assoc,and_comm,and_left_comm]
  | exact .unknown

def liveScore : Pilot.Finding (∀ (p : Parameter) (d : Input p), (model p).accepts d →
    ∀ x : Plan p, (submitted p).value d x = score d x) := by
  first
  | ortopia_try 640000 =>
    apply Pilot.Finding.equivalent
    intro p d hd x
    solve
    | exact scoreGold d x hd
    | rfl
    | simpa only [submitted,add_zero,zero_add,mul_one,one_mul] using scoreGold d x hd
    | simp only [submitted,score,add_zero,zero_add,mul_one,one_mul]
    | rw [← scoreGold d x hd]
      simp only [submitted,model,add_zero,zero_add,mul_one,one_mul]
    | rw [← scoreGold d x hd]
      dsimp [submitted,model]
      ring
  | exact .unknown

def liveGraph : Pilot.Finding (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  first
  | ortopia_try 640000 =>
    have rowsOK := liveRows.proved (by rfl)
    have scoreOK := liveScore.proved (by rfl)
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, (rowsOK p d hd x).mpr ((rowGold d x hd).mp hx), ?_, ?_⟩
      · rfl
      · exact (scoreOK p d hd x).trans (scoreGold d x hd).symm
    · intro d hd x hx
      refine ⟨x, (rowGold d x hd).mpr ((rowsOK p d hd x).mp hx), ?_, ?_⟩
      · rfl
      · exact (scoreGold d x hd).trans (scoreOK p d hd x).symm
  | exact .unknown
end Direct30
end
#reduce Direct30.liveRows.status
#reduce Direct30.liveScore.status
#reduce Direct30.liveGraph.status
