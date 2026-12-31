"""Transfer electric-fleet schedules after excluding diagonal arcs.

A zero-on-invalid mask and the role partition force every loop to zero.
The diagonal power-clock inequality follows from exclusivity and the
horizon bound. For battery updates, nonnegative charging and the limit
on total sales imply the omitted diagonal upper bound.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and all("def " + key + " " in reference for key in (
                "binaryArcs", "binaryCharging", "noLoop", "chargeWhenVisited", "energyExact",
                "cargoExact", "prefixCharge", "nodeRoles", "startTime", "powerClock"))
            and all(t in rows for t in (
                ".arc", ".soc", ".charge", ".sell", ".role", ".cargo", ".arrival", ".delta", "≠")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a direct fleet schedule with role-specific charge and load constraints")
    return _PROOF


_PROOF = """
open WholeReference
open scoped BigOperators
namespace Fleet
variable {p : GParam} (d : GInput p) (x : GPlan p)

private theorem shift :
    (∑ _ : Fin p.period, d.delta) = d.delta * p.period := by
  simp [nsmul_eq_mul,mul_comm]

private theorem gate {i : Fin p.node} (h : ∀ m k, d.role i = 2 → x.charge i m k = 0 ∧ x.sell i m k = 0)
    (k : Fin p.vehicle) :
    (if d.role i = 2 then 0 else d.delta * ∑ m, (x.charge i m k - x.sell i m k)) =
      d.delta * ∑ m, (x.charge i m k - x.sell i m k) := by
  split
  · rename_i e
    simp [fun m => (h m k e).1,fun m => (h m k e).2]
  · rfl

private theorem incoming (k : Fin p.vehicle) (i : Fin p.node)
    (z : ∀ j, d.role j = 1 → x.arc j i k = 0) (diag : x.arc i i k = 0) :
    (∑ j, if ¬d.role j = 1 ∧ ¬j = i then x.arc j i k else 0) = ∑ j,x.arc j i k := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : d.role j = 1
  · simp [h,z j h]
  · by_cases e : j = i
    · simp [e,diag]
    · simp [h,e]

private theorem redundant {n : Nat} (t : Fin n) (δ z a : ℝ)
    (hd : 0 < δ) (hz : z ≤ 1) (ha : 0 ≤ a) :
    ((t.val:ℝ)+1)*δ*z - δ*n ≤ a := by
  have e : (t.val:ℝ)+1 ≤ n := by exact_mod_cast t.isLt
  have f : 0 ≤ (t.val:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have h := mul_le_of_le_one_right (mul_nonneg f hd.le) hz
  linarith [mul_le_mul_of_nonneg_right e hd.le]
end Fleet
open Fleet

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 3900000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).accepts d →
        ((gold p).feasible d x ↔ (submitted p).feasible d x))
        (cost : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) =>
        ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold, WholeReference.model, objective, submitted]
      simp only [div_one,Finset.mul_sum, mul_ite, mul_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : d.role i = 2
      · simp [e]
      · simp [e]
        apply Finset.sum_congr rfl
        intro t _
        ring
    case rows =>
      intro d x hd
      dsimp only [gold, WholeReference.model, submitted, binaryArcs, binaryCharging, domains, once, returnOnce,
        balance, serviceClock, powerClock, windows, initial, energyUpper, chargeMax, sellMax, exclusive,
        beforeCharge, cargoUpper, visitedEnergy, departOnce, noLoop, stationOnce, chargeWhenVisited, energyExact,
        cargoExact, prefixCharge, startTime]
      simp only [div_one,shift d,Nat.cast_le,← sub_add_eq_sub_sub]
      constructor
      · rintro ⟨arc,bin,dom,one,ret,bal,svc,pow,win,ini,eu,cm,sm,ex,bc,cu,ve,dep,loop,so,cv,ee,ce,pc,st⟩
        have inc (i k) (h : d.role i = 3) := incoming d x k i
          (fun j e => (arc j i k).2 (fun g => g.1 e)) (loop i k (.inr h))
        have g (i k) := gate d x (i := i) (fun m l => (bin i m l).2) k
        refine ⟨?_,?_,one,fun k i => bal i k,fun k i => dep i k,fun k i => ret i k,
          ?_,?_,fun k i t => ex i t k,fun i k => ⟨(dom i k).1,win i k⟩,st,
          fun k i j h => svc i j k ⟨h.1,h.2.1⟩,?_,fun k i t => bc i t k,
          fun i k => ⟨(dom i k).2.1,(dom i k).2.2.1⟩,fun i k => (dom i k).2.2.2,ini,?_,?_,
          fun k i j h => cu i j k ⟨h.1,h.2.1⟩,fun k i => ve i k,
          fun k i h => ⟨cm i k h,sm i k h⟩,fun k i t => pc i t k⟩
        · intro i j k
          split
          · rename_i h
            exact (arc i j k).1 ⟨h.1,h.2.1⟩
          · rename_i h
            by_cases e : ¬d.role i = 1 ∧ ¬d.role j = 0
            · have f : i = j := by by_contra t; exact h ⟨e.1,e.2,t⟩
              subst j
              have roles := hd.1 i
              norm_num at roles
              exact loop i k (roles.resolve_left e.2 |>.resolve_left e.1)
            · exact (arc i j k).2 e
        · intro i t k
          split
          · exact (bin i t k).2 (by assumption)
          · exact (bin i t k).1 (by assumption)
        · intro k i h
          rw [← inc i k h]
          exact so i k h
        · intro k i t h
          rw [← inc i k h]
          exact cv i t k h
        · exact fun k i j t h => pow i j t k ⟨h.1.symm,h.2.1⟩
        · intro k i j h v
          rw [g]
          exact ⟨ee i j k ⟨⟨h.1,h.2.1⟩,v⟩,ce i j k ⟨⟨h.1,h.2.1⟩,v⟩⟩
        · intro k i j h
          rw [g]
          exact eu i j k ⟨h.1,h.2.1⟩
      · rintro ⟨arc,bin,one,bal,dep,ret,so,cv,ex,win,st,svc,pow,bc,soc,car,ini,eqv,eu,cu,ve,lim,pc⟩
        have diag (i k) : x.arc i i k = 0 := by simpa using arc i i k
        have inc (i k) := incoming d x k i (fun j e => by simpa [e] using arc j i k) (diag i k)
        have g (i k) := gate d x (i := i) (fun m l e => by simpa [e] using bin i m l) k
        have exactUse (i j k) (h : (¬d.role i = 1 ∧ ¬d.role j = 0) ∧ x.arc i j k = 1) :
            x.soc j k = x.soc i k + d.delta * (∑ t, (x.charge i t k - x.sell i t k)) - d.energy i j ∧
            x.cargo j k = x.cargo i k - d.qty i := by
          have ne : i ≠ j := by
            rintro rfl
            exact zero_ne_one ((diag i k).symm.trans h.2)
          have q := eqv k i j ⟨h.1.1,h.1.2,ne⟩ h.2
          rw [g] at q
          exact q
        refine ⟨?_,?_,fun i k => ⟨(win i k).1,(soc i k).1,(soc i k).2,car i k⟩,one,
          fun i k => ret k i,fun i k => bal k i,?_,?_,fun i k => (win i k).2,ini,?_,
          fun i k h => (lim k i h).1,fun i k h => (lim k i h).2,fun i t k => ex k i t,
          fun i t k => bc k i t,?_,fun i k => ve k i,fun i k => dep k i,fun i k _ => diag i k,
          ?_,?_,fun i j k h => (exactUse i j k h).1,fun i j k h => (exactUse i j k h).2,
          fun i t k => pc k i t,st⟩
        · intro i j k
          constructor
          · intro h
            by_cases e : i = j
            · subst j
              exact .inl (diag i k)
            · simpa [h.1,h.2,e] using arc i j k
          · intro h
            simpa [show ¬ (d.role i ≠ 1 ∧ d.role j ≠ 0 ∧ i ≠ j) from fun u => h ⟨u.1,u.2.1⟩] using arc i j k
        · exact fun i t k => ⟨fun e => by simpa [e] using bin i t k, fun e => by simpa [e] using bin i t k⟩
        · intro i j k h
          by_cases e : i = j
          · subst j
            simp [diag,mul_nonneg hd.2.2.1.1.le (Nat.cast_nonneg (α := ℝ) p.period)]
          · exact svc k i j ⟨h.1,h.2,e⟩
        · intro i j t k h
          by_cases e : i = j
          · subst j
            have r := h.1.resolve_left h.2
            have e2 : d.role i ≠ 2 := by rw [r];norm_num
            simpa only [diag,mul_zero,add_zero,sub_zero,mul_one] using
              redundant t d.delta _ _ hd.2.2.1.1 (ex k i t e2) (win i k).1
          · exact pow k i j t ⟨h.1.symm,h.2,e⟩
        · intro i j k h
          by_cases e : i = j
          · subst j
            simp only [diag,mul_zero,sub_zero,mul_one]
            by_cases b : d.role i = 2
            · rw [← g i k,if_pos b]
              simpa using hd.2.2.1.2.1.le
            · have non : 0 ≤ ∑ t,x.charge i t k := by
                apply Finset.sum_nonneg
                intro t _
                rcases (show _ ∧ _ from by simpa [b] using bin i t k).1 with w|w <;> simp [w]
              rw [Finset.sum_sub_distrib,mul_sub]
              linarith [(lim k i b).2,(soc i k).2,mul_nonneg hd.2.2.1.1.le non]
          · have q := eu k i j ⟨h.1,h.2,e⟩
            rw [g] at q
            exact q
        · intro i j k h
          by_cases e : i = j
          · subst j
            simp [diag,hd.2.2.1.2.2.2]
          · exact cu k i j ⟨h.1,h.2,e⟩
        · intro i k h
          rw [inc]
          exact so k i h
        · intro i t k h
          rw [inc]
          exact cv k i t h
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨x,(rows d x hd).mp h,rfl,(cost d x).symm⟩
    · exact fun d hd x h => ⟨x,(rows d x hd).mpr h,rfl,cost d x⟩
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
