"""Transfer commitment and piecewise fuel constraints along a finite tree.

Induction identifies reachable nodes. The accepted period increments
justify the truncated time window. Strict breakpoints make the inverse
of linear interpolation valid even at a shared endpoint.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Tactic.FieldSimp",
           "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.Ring",
           "Mathlib.Tactic.NormNum",
           "Mathlib.Order.Fin")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("private inductive Descendant ", "private def bit ",
                                              "private def previous ", "private def pwl ",
                                              "d.period", "d.powerBreak"))
            and all(t in compiled.get("feasible", "") for t in (
                ".online", ".start", ".fuelCost", ".powerBreak", ".costBreak",
                ".minUp", ".minDown", ".parent", ".terminalStorage", "Fin.castSucc")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private bit previous Descendant isLeaf pwl from WholeReference
namespace PiecewisePath
variable {p : GParam} (d : GInput p)
private theorem closure (hd : (gold p).accepts d) (i j : N p) (k : Nat) :
    ((∀ A : Set (N p), i ∈ A ∧ (∀ a b, a ∈ A ∧ d.parent b = some a → b ∈ A) → j ∈ A) ∧
      (d.period j).val ≥ (d.period i).val ∧ (d.period j).val - (d.period i).val < k) ↔
    Descendant d i j ∧ (d.period j).val < (d.period i).val + k := by
  constructor
  · rintro ⟨h,e,z⟩
    exact ⟨h {a | Descendant d i a} ⟨.self,fun a b r => .step r.1 r.2⟩,by omega⟩
  · rintro ⟨h,z⟩
    have path : ∀ A : Set (N p), i ∈ A ∧ (∀ a b, a ∈ A ∧ d.parent b = some a → b ∈ A) → j ∈ A := by
      rintro A ⟨seed,step⟩
      clear z
      induction h with
      | self => exact seed
      | step _ e ih => exact step _ _ ⟨ih,e⟩
    have time : (d.period j).val ≥ (d.period i).val := by
      clear z path
      induction h with
      | self => exact le_rfl
      | step _ e ih =>
        rw [hd.2.2.2.2.2.2.1 _ _ e]
        omega
    exact ⟨path,time,by omega⟩

private theorem prevBit (i : N p) (f : N p → Bool) (a : Bool) :
    (if d.parent i = none then (if a then (1:ℝ) else 0)
      else ∑ j, if d.parent i = some j ∧ f j = true then (1:ℝ) else 0) =
    bit (previous d i f a) := by
  cases e : d.parent i <;> simp [e,previous,bit,ite_and]
private theorem prev (i : N p) (f : N p → ℝ) (a : ℝ) :
    (if d.parent i = none then a else ∑ j, if d.parent i = some j then f j else 0) =
    previous d i f a := by
  cases e : d.parent i <;> simp [e,previous]
private theorem switches (pr curr active v : Bool) (a : bit curr - bit pr ≤ bit active)
    (b : bit active ≤ bit curr) (c : bit active ≤ 1-bit pr) :
    ((bit curr - bit pr ≤ bit v) ↔ (active = true → v = true)) ∧
    ((bit pr - bit curr ≤ 1-bit v) ↔ (bit pr - bit curr + bit active = 1 → v = false)) := by
  cases pr <;> cases curr <;> cases active <;> cases v <;> norm_num [bit] at *

private theorem segment (l u a b x y : ℝ) (h : l < u) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*l+t*u ∧ y = (1-t)*a+t*b) ↔
    l ≤ x ∧ x ≤ u ∧ y = a + (b-a)/(u-l)*(x-l) := by
  have h0 := sub_pos.mpr h
  have hn := h0.ne'
  constructor
  · rintro ⟨t,lo,hi,rfl,rfl⟩
    refine ⟨by nlinarith [mul_nonneg lo h0.le],by nlinarith [mul_nonneg (sub_nonneg.mpr hi) h0.le],?_⟩
    field_simp
    ring
  · rintro ⟨lo,hi,rfl⟩
    refine ⟨(x-l)/(u-l),div_nonneg (sub_nonneg.mpr lo) h0.le,
      (div_le_iff h0).mpr (by linarith),?_,?_⟩ <;> field_simp <;> ring
private theorem graph (hd : (gold p).accepts d) (x y : ℝ) :
    pwl d x y ↔ ∃ m : Fin p.segments,
      d.powerBreak m.castSucc ≤ x ∧ x ≤ d.powerBreak m.succ ∧
      (x = d.powerBreak (Fin.last p.segments) → m.val+1 = p.segments) ∧
      y = d.costBreak m.castSucc + (d.costBreak m.succ-d.costBreak m.castSucc) /
        (d.powerBreak m.succ-d.powerBreak m.castSucc)*(x-d.powerBreak m.castSucc) := by
  unfold pwl
  apply exists_congr
  intro m
  have up := hd.2.2.2.2.1
  rw [segment _ _ _ _ _ _ (up m)]
  refine ⟨fun r => ⟨r.1,r.2.1,?_,r.2.2⟩,fun r => ⟨r.1,r.2.1,r.2.2.2⟩⟩
  intro e
  have mono : StrictMono d.powerBreak := Fin.strictMono_iff_lt_succ.mpr up
  have a := mono.le_iff_le.mp (e ▸ r.2.1 : d.powerBreak (Fin.last p.segments) ≤ d.powerBreak m.succ)
  have eq := le_antisymm (Fin.le_last m.succ) a
  exact congrArg Fin.val eq
end PiecewisePath
open PiecewisePath
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).accepts d →
        ((gold p).feasible d x ↔ (submitted p).feasible d x))
        (cost : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) =>
        ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted]
      simp only [prevBit]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [bit]
      ring
    case rows =>
      intro d x hd
      dsimp only [gold,WholeReference.model,submitted]
      simp only [prevBit,prev,closure d hd,← graph d hd]
      constructor
      · rintro ⟨ahead,ok⟩
        refine ⟨⟨ahead,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          intro i
          obtain ⟨up,dn,lo,hi,st,l,u,ru,rd,s,b,pwl,rt,cp,cm,dp,dm,sl,sh,term,op,fp⟩ := ok i
        · exact rt
        · exact ⟨op,l,u⟩
        · exact ⟨hi,st,lo⟩
        · rintro h j ⟨a,z⟩
          exact (switches _ _ _ (x.online j) lo hi st).1.mp (up j a z) h
        · rintro h j ⟨a,z⟩
          exact (switches _ _ _ (x.online j) lo hi st).2.mp (dn j a z) h
        · exact ru
        · exact rd
        · exact ⟨cp,cm⟩
        · exact ⟨dp,dm⟩
        · exact s
        · exact ⟨sl,sh⟩
        · exact fun leaf bound e => term bound e (fun j h => leaf ⟨j,h⟩)
        · exact b
        · exact ⟨fp,pwl⟩
      · rintro ⟨⟨ahead,rt⟩,out,st,up,dn,ru,rd,ch,di,s,sl,term,b,f⟩
        refine ⟨ahead,?_⟩
        intro i
        have aux (j : N p) := switches (previous d i x.online d.initialOn) (x.online i) (x.start i)
          (x.online j) (st i).2.2 (st i).1 (st i).2.1
        exact ⟨fun j a z => (aux j).1.mpr (fun h => up i h j ⟨a,z⟩),
          fun j a z => (aux j).2.mpr (fun h => dn i h j ⟨a,z⟩),
          (st i).2.2,(st i).1,(st i).2.1,(out i).2.1,(out i).2.2,ru i,rd i,s i,b i,(f i).2,
          rt i,(ch i).1,(ch i).2,(di i).1,(di i).2,(sl i).1,(sl i).2,
          fun bound e leaf => term i (fun ⟨j,h⟩ => leaf j h) bound e,(out i).1,(f i).1⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨x,(rows d x hd).mp h,rfl,(cost d x).symm⟩
    · exact fun d hd x h => ⟨x,(rows d x hd).mpr h,rfl,cost d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
