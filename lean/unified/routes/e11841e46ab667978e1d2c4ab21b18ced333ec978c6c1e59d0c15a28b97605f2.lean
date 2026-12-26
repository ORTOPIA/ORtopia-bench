import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 6700000
namespace EV
variable {p : GParam} (d : GInput p) (x : GPlan p)
abbrev Ord (p : GParam) := Fin p.node → Fin p.vehicle → ℝ
def rankOk (o : Ord p) :=
  (∀ i k,0 ≤ o i k ∧ o i k ≤ (p.node:ℝ)-1 ∧ (d.role i=0 → o i k=0)) ∧
  ∀ i j k,x.arc i j k = 1 → o j k ≥ o i k + 1
def physical := ∀ i j,i≠j → d.role i≠0 → d.role i≠1 → d.role j≠0 → d.role j≠1 →
  0 < d.travel i j + d.svc i
theorem order (hd : (gold p).accepts d) (pos : physical d) (h : (gold p).feasible d x) :
    ∃ o,rankOk d x o := by
  obtain ⟨roles,_,_,dt⟩ := hd
  obtain ⟨ar,_,b,_,_,_,tm,_,_,_,_,_,_,_,_,_,_,_,loop,_⟩ := h
  simp only [nodeRoles,div_one,noLoop] at roles loop
  let val := fun i k => if d.role i=0 then (-1:ℝ) else if d.role i=1 then x.arrival i k+1 else x.arrival i k
  have inc (i j k) (a : x.arc i j k=1) : val i k < val j k := by
    have allowed : (¬d.role i=1) ∧ ¬d.role j=0 := by
      by_contra no;have z := (ar i j k).2 no;linarith
    have v := tm i j k allowed
    rw [a] at v
    have nz := (dt.1 i j).1
    have ns := (dt.2 i).1
    have dif : i ≠ j := by
      intro e;subst j
      rcases roles i with h|h|h
      · exact allowed.2 h
      · exact allowed.1 h
      · linarith [loop i k h]
    dsimp only [val]
    rw [if_neg allowed.2]
    by_cases q : d.role i=0
    · rw [if_pos q];split <;> linarith [(b j k).1]
    rw [if_neg q,if_neg allowed.1]
    split
    · linarith
    · next no => linarith [pos i j dif q allowed.1 allowed.2 no]
  let S := fun i k => Finset.univ.filter fun j => val j k < val i k
  refine ⟨fun i k => ((S i k).card:ℝ),?_,?_⟩
  · intro i k
    have up : (S i k).card < p.node := by
      have sub : S i k ⊂ Finset.univ := ⟨Finset.subset_univ _,fun z => lt_irrefl _ (Finset.mem_filter.mp (z (Finset.mem_univ i))).2⟩
      simpa using Finset.card_lt_card sub
    refine ⟨Nat.cast_nonneg _,?_,?_⟩
    · have l : ((S i k).card:ℝ) + 1 ≤ p.node := by exact_mod_cast up
      linarith
    · intro zero
      have none : S i k = ∅ := by
        apply Finset.eq_empty_of_forall_not_mem;intro j e
        have z := (Finset.mem_filter.mp e).2
        dsimp only [val] at z;rw [if_pos zero] at z;split_ifs at z <;> linarith [(b j k).1]
      simp [none]
  · intro i j k a
    have sub : S i k ⊂ S j k := by
      constructor
      · intro l hl;exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,lt_trans (Finset.mem_filter.mp hl).2 (inc i j k a)⟩
      · intro q
        have e : i ∈ S j k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc i j k a⟩
        exact lt_irrefl _ (Finset.mem_filter.mp (q e)).2
    have e : (S i k).card + 1 ≤ (S j k).card := Finset.card_lt_card sub
    change ((S i k).card:ℝ) + 1 ≤ (S j k).card
    exact_mod_cast e
theorem count (ar : binaryArcs p d x) (lo : noLoop p d x) (i k) (z : d.role i=3) :
    (∑ j,if (¬d.role j=1) ∧ ¬j=i then x.arc j i k else 0) = ∑ j,x.arc j i k := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next no =>
      by_cases e : j=i
      · subst j; exact (lo i k (Or.inr (by simpa using z))).symm
      · exact ((ar j i k).2 (fun y => no ⟨y.1,e⟩)).symm
theorem clock : (∑ _ : Fin p.period,d.delta) = d.delta * (p.period:ℝ) := by
  simp [nsmul_eq_mul,mul_comm]
theorem eqv (o : Ord p) :
    ((gold p).feasible d x ∧ rankOk d x o) ↔ (submitted p).feasible d (x,o) := by
  have fi (i j : Fin p.period) : ((i.val:ℝ) ≤ j.val) ↔ i≤j := by exact_mod_cast Iff.rfl
  dsimp only [gold,WholeReference.model,submitted]
  constructor
  · rintro ⟨⟨a,b,c,w,r,e,t,m,u,f,g,h,l,y,j,n,v,q,s,A,B,C,D,E,F⟩,o1,o2⟩
    have cnt := count d x a s
    simp only [binaryCharging,once,balance,powerClock,chargeMax,sellMax,exclusive,beforeCharge,visitedEnergy,
      stationOnce,noLoop,chargeWhenVisited,prefixCharge,div_one,fi,clock,serviceClock] at b w e m h l y j v A s B E t
    refine ⟨?_,?_,w,e,fun i k => ⟨q i k,r i k⟩,?_,fun i k => ⟨⟨(o1 i k).1,(o1 i k).2.1⟩,(o1 i k).2.2⟩,o2,?_,?_,
      fun i k => ⟨(c i k).1,u i k,F i k⟩,t,?_,fun i k z => j i z k,
      fun i k => ⟨⟨(c i k).2.1,(c i k).2.2.1⟩,(c i k).2.2.2,f i k⟩,?_,
      fun i j k z => ⟨g i j k z,n i j k z⟩,v,fun i k z => ⟨h i k z,l i k z⟩,fun i k m => E i m k⟩
    · intro i j k;have z := a i j k
      refine ⟨?_,z.2⟩
      by_cases b : (¬d.role i=1) ∧ ¬d.role j=0
      · exact z.1 b
      · exact Or.inl (z.2 b)
    · rintro i _ k ⟨rfl,z⟩;exact s _ k z
    · intro i k z;rw [← cnt i k z];exact A i k z
    · intro i k z
      by_cases eq : d.role i = 2
      · obtain ⟨e1,e2⟩ := (b i z k).2 eq
        simp [e1,e2]
      · exact ⟨((b i z k).1 eq).1,((b i z k).1 eq).2,y i z k eq,fun h => False.elim (eq h)⟩
    · intro i k z e;rw [← cnt i k e];exact B i z k e
    · intro i j k z a;exact m i j z k ⟨a.2.symm,a.1.2⟩
    · intro i j k v
      exact ⟨C i j k v,D i j k v⟩
  · rintro ⟨a,n,w,e,q,t,r,s,b,l,g,y,u,f,m,h,v,z,o,j⟩
    have ar : binaryArcs p d x := fun i j k => ⟨fun _ => (a i j k).1,(a i j k).2⟩
    have lo : noLoop p d x := by
      simp only [noLoop,div_one];exact fun i k h => n i i k ⟨rfl,h⟩
    have cnt := count d x ar lo
    refine ⟨⟨ar,?_,fun i k => ⟨(g i k).1,(m i k).1.1,(m i k).1.2,(m i k).2.1⟩,
      ?_,fun i k => (q i k).2,?_,?_,?_,fun i k => (g i k).2.1,fun i k => (m i k).2.2,
      fun i j k a => (v i j k a).1,?_,?_,?_,?_,fun i j k a => (v i j k a).2,?_,
      fun i k => (q i k).1,lo,?_,?_,?_,?_,?_,fun i k => (g i k).2.2⟩,fun i k => ⟨(r i k).1.1,(r i k).1.2,(r i k).2⟩,s⟩
    · simp only [binaryCharging,div_one]
      intro i t k
      have c := b i k t
      refine ⟨fun _ => ⟨c.1,c.2.1⟩,fun z => ?_⟩
      have f := c.2.2.2 z
      rcases c.1 with x1|x1 <;> rcases c.2.1 with x2|x2 <;> constructor <;> linarith
    · simpa only [once,div_one] using w
    · simpa only [balance,div_one] using e
    · simpa only [serviceClock,clock] using y
    · simp only [powerClock,clock,div_one]
      intro i j t k h
      have no : ¬d.role i=1 := by rcases h.1 with e|e <;> rw [e] <;> norm_num
      exact u i j k t ⟨⟨no,h.2⟩,h.1.symm⟩
    · simp only [chargeMax,div_one];exact fun i k a => (o i k a).1
    · simp only [sellMax,div_one];exact fun i k a => (o i k a).2
    · simp only [exclusive,div_one];exact fun i t k _ => (b i k t).2.2.1
    · simp only [beforeCharge,div_one,clock];exact fun i t k => f i k t
    · simpa only [visitedEnergy,div_one] using z
    · simp only [stationOnce,div_one]
      intro i k h;rw [cnt i k h];exact t i k h
    · simp only [chargeWhenVisited,div_one]
      intro i t k h;rw [cnt i k h];exact l i k t h
    · exact fun i j k a => (h i j k a).1
    · exact fun i j k a => (h i j k a).2
    · simp only [prefixCharge,div_one,fi];exact fun i t k => j i k t


theorem cost (o : Ord p) : (submitted p).value d (x,o) = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model,objective]
  simp only [div_one,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·) _ rfl
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro i _
  by_cases q : d.role i=2 <;> simp [q,mul_comm]
def routes (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ physical d}
theorem fullClaim : ∀ p, PlanGraph.Equivalent (routes p) (submitted p) := by
  intro p;apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    obtain ⟨o,w⟩ := order d x hd.1 hd.2 h
    exact ⟨(x,o),(eqv d x o).mp ⟨h,w⟩,rfl,cost d x o⟩
  · exact fun d hd x h => ⟨x.1,((eqv d x.1 x.2).mpr h).1,rfl,(cost d x.1 x.2).symm⟩
def path (k : Fin p.vehicle) (i j : Fin p.node) := Relation.TransGen (fun a b => x.arc a b k = 1) i j
def noCycles := ∀ k i,¬ path x k i i
theorem characterize (h : (gold p).feasible d x) : (∃ o,rankOk d x o) ↔ noCycles x := by
  constructor
  · rintro ⟨o,_,q⟩ k i a
    have step (a b : Fin p.node) (w : path x k a b) : o a k < o b k := by
      induction w with
      | single e => linarith [q _ _ k e]
      | tail _ e ih => linarith [q _ _ k e]
    exact (step _ _ a).false
  · intro ac
    let S := fun i k => Finset.univ.filter fun j => path x k j i
    refine ⟨fun i k => ((S i k).card:ℝ),?_,?_⟩
    · intro i k
      have sub : S i k ⊂ Finset.univ := ⟨Finset.subset_univ _,fun z => ac k i (Finset.mem_filter.mp (z (Finset.mem_univ i))).2⟩
      have up : (S i k).card + 1 ≤ p.node := by
        have a : (S i k).card < p.node := by simpa using Finset.card_lt_card sub
        exact a
      refine ⟨Nat.cast_nonneg _,?_,?_⟩
      · have l : ((S i k).card:ℝ)+1 ≤ p.node := by exact_mod_cast up
        linarith
      · intro r
        have none : S i k = ∅ := by
          apply Finset.eq_empty_of_forall_not_mem
          intro j e
          have z := (Finset.mem_filter.mp e).2
          change path x k j i at z
          have bad (t) (e : x.arc t i k = 1) : False := by
            have b := (h.1 t i k).2 (fun y => y.2 r)
            linarith
          cases z with
          | single e => exact bad _ e
          | tail _ e => exact bad _ e
        simp [none]
    · intro i j k a
      have sub : S i k ⊂ S j k := by
        constructor
        · intro l hl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,Relation.TransGen.tail (Finset.mem_filter.mp hl).2 a⟩
        · intro q
          have e : i ∈ S j k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.TransGen.single a⟩
          exact ac k i (Finset.mem_filter.mp (q e)).2
      have e : (S i k).card + 1 ≤ (S j k).card := Finset.card_lt_card sub
      change ((S i k).card:ℝ) + 1 ≤ (S j k).card
      exact_mod_cast e
def road (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ noCycles x}
theorem evenAtZero : ∀ p,PlanGraph.Equivalent (road p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    obtain ⟨o,w⟩ := (characterize d x h.1).mpr h.2
    exact ⟨(x,o),(eqv d x o).mp ⟨h.1,w⟩,rfl,cost d x o⟩
  · intro d hd z h
    obtain ⟨a,b⟩ := (eqv d z.1 z.2).mpr h
    exact ⟨z.1,⟨a,(characterize d z.1 a).mp ⟨z.2,b⟩⟩,rfl,(cost d z.1 z.2).symm⟩
end EV
end
#print axioms EV.order
#print axioms EV.eqv
#print axioms EV.fullClaim
#print axioms EV.characterize
#print axioms EV.evenAtZero

#check EV.order
#check EV.eqv
#check EV.fullClaim
#check EV.characterize
#check EV.evenAtZero
