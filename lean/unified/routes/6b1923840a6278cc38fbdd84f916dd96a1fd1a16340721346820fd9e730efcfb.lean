import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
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
-- import Mathlib.Tactic.FieldSimp
namespace Visits
open WholeReference
open scoped BigOperators
variable {p : GParam} {d : GInput p} {x : GPlan p}
theorem data (hd : (gold p).accepts d) (c : C p) :
    0 < d.storage c ∧ (∀ o, d.storage c ≤ d.demand o c) ∧
    ∀ b, 0 < d.priorWeight c b ∧ (∀ k, 0 < d.prior c b k) ∧ ∑ k,d.prior c b k=1 := by
  have z := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 c
  exact ⟨z.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2⟩

theorem reset (hd : (gold p).accepts d) (s : State p) (a : Itinerary p)
    (ha : allowed d s a) (o : O p) : closing d s a o = emptyState p := by
  funext c
  obtain ⟨pos,ub,_⟩ := data hd c
  have b := (ha.2.2 c).trans (ub o)
  simp [closing,emptyState,max_eq_left (sub_nonpos.mpr b),pos.not_le]

theorem mass (hd : (gold p).accepts d) (rule : Policy p) (u : U p) (c : C p) (b : Bool) :
    (∀ k, 0 ≤ estimate d rule u c b k) ∧ (∑ k, estimate d rule u c b k) ≤ 1 := by
  obtain ⟨w,prior,normal⟩ := (data hd c).2.2 b
  let seen := fun t : Nat => if t=0 then d.initial else emptyState p
  let days := (Finset.range (d.simLength u)).filter fun t => seen t c = b
  let hit := fun k : A p c => days.filter fun t => count (rule (seen t)) c = k.val
  have total : (∑ k, (hit k).card) ≤ days.card := by
    have row : ∀ t, (∑ k : A p c, if count (rule (seen t)) c = k.val then 1 else 0) ≤ (1:Nat) := by
      intro t
      by_cases e : count (rule (seen t)) c < p.bound c + 1
      · let j : A p c := ⟨_,e⟩
        have eq : ∀ k : A p c, count (rule (seen t)) c = k.val ↔ k=j :=
          fun k => ⟨fun h => Fin.ext h.symm,fun h => h.symm ▸ rfl⟩
        simp [eq]
      · have ne : ∀ k : A p c, count (rule (seen t)) c ≠ k.val :=
          fun k h => e (h.symm ▸ k.isLt)
        simp [ne]
    have h := Finset.sum_le_sum (s:=days) (fun t _ => row t)
    rw [Finset.sum_comm] at h
    simpa [hit,Finset.sum_boole] using h
  change (∀ k, 0 ≤ (d.priorWeight c b*d.prior c b k + ((hit k).card:ℝ))/(d.priorWeight c b+days.card)) ∧
    (∑ k,(d.priorWeight c b*d.prior c b k + ((hit k).card:ℝ))/(d.priorWeight c b+days.card)) ≤ 1
  constructor
  · intro k
    have := prior k
    positivity
  · rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,normal,mul_one,div_le_one (by positivity)]
    simp only [← Nat.cast_sum]
    exact add_le_add_left (by exact_mod_cast total) _

variable {rule : Policy p} {u : U p} {v : Table p}
def tail (d : GInput p) (rule : Policy p) (u : U p) (v : Table p) (c : C p) :=
  d.discount * ∑ k,estimate d rule u c false k*v c false k
def upper (d : GInput p) (rule : Policy p) (u : U p) (v : Table p) :=
  ∀ c s k n q, localOK d c s k n q → immediate d false c s n q + tail d rule u v c ≤ v c s k
def sumRow (v : Table p) (c : C p) := ∑ s : Bool, ∑ k, v c s k
def reward (d : GInput p) (r : Table p) := ∀ c s k,
  (∀ n q, localOK d c s k n q → immediate d false c s n q ≤ r c s k) ∧
    ∃ n q, localOK d c s k n q ∧ r c s k = immediate d false c s n q
def lp (d : GInput p) (rule : Policy p) (u : U p) (v : Table p) :=
  (∃ r, reward d r) ∧ upper d rule u v ∧
  ∀ (w : Table p), upper d rule u w → ∀ c, sumRow v c ≤ sumRow w c

theorem law (hd : (gold p).accepts d) {w : Table p}
    (le : ∀ c s k, w c s k ≤ v c s k) (c : C p) : tail d rule u w c ≤ tail d rule u v c := by
  apply mul_le_mul_of_nonneg_left _ hd.2.2.2.2.2.2.2.1
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (le c false k)
    ((mass hd rule u c false).1 k))

theorem minimal (hd : (gold p).accepts d) (hv : customerValues d rule u v)
    {w : Table p} (hw : upper d rule u w) (c : C p) (s : Bool) (k : A p c) :
    v c s k ≤ w c s k := by
  have nonneg := hd.2.2.2.2.2.2.2.1
  have strict := hd.2.2.2.2.2.2.2.2.1
  let Δ := tail d rule u v c - tail d rule u w c
  have bound : ∀ z j, v c z j - w c z j ≤ Δ := by
    intro z j
    obtain ⟨n,q,ha,e⟩ := (hv c z j).2
    change v c z j = immediate d false c z n q + tail d rule u v c at e
    dsimp only [Δ]
    linarith [hw c z j n q ha]
  have z : Δ ≤ 0 := by
    by_contra! h
    obtain ⟨pos,cap⟩ := mass hd rule u c false
    have eq : Δ = d.discount * ∑ j, estimate d rule u c false j*(v c false j-w c false j) := by
      simp only [Δ,tail,mul_sub,Finset.sum_sub_distrib]
    have b : Δ ≤ d.discount * ((∑ j, estimate d rule u c false j)*Δ) := by
      rw [eq,Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ nonneg
      apply Finset.sum_le_sum
      intro j _
      rw [← eq]
      exact mul_le_mul_of_nonneg_left (bound false j) (pos j)
    have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.le cap) nonneg
    exact (lt_irrefl Δ) (lt_of_le_of_lt (b.trans e) (mul_lt_of_lt_one_left h strict))
  exact sub_nonpos.mp ((bound s k).trans z)

theorem lpEq (hd : (gold p).accepts d) :
    lp d rule u v ↔ customerValues d rule u v := by
  constructor
  · rintro ⟨⟨r,hr⟩,base,best⟩
    let w : Table p := fun c s k => r c s k + tail d rule u v c
    have le : ∀ c s k, w c s k ≤ v c s k := by
      intro c s k
      obtain ⟨n,q,h,e⟩ := (hr c s k).2
      dsimp only [w]
      rw [e]
      exact base c s k n q h
    have ok : upper d rule u w := by
      intro c s k n q h
      exact add_le_add ((hr c s k).1 _ _ h) (law hd le c)
    intro c s k
    obtain ⟨n,q,h,e⟩ := (hr c s k).2
    refine ⟨base c s k,n,q,h,?_⟩
    change v c s k = immediate d false c s n q + tail d rule u v c
    rw [← e]
    apply le_antisymm _ (le c s k)
    by_contra! b
    have smaller : sumRow w c < sumRow v c :=
      Finset.sum_lt_sum (fun z _ => Finset.sum_le_sum (fun j _ => le c z j))
        ⟨s,Finset.mem_univ _,Finset.sum_lt_sum (fun j _ => le c s j) ⟨k,Finset.mem_univ _,b⟩⟩
    exact (not_lt_of_ge (best w ok c)) smaller
  · intro hv
    refine ⟨⟨fun c s k => v c s k - tail d rule u v c,?_⟩,fun c s k => (hv c s k).1,?_⟩
    · intro c s k
      obtain ⟨n,q,h,e⟩ := (hv c s k).2
      refine ⟨fun i t a => le_sub_iff_add_le.mpr ((hv c s k).1 i t a),n,q,h,?_⟩
      exact sub_eq_iff_eq_add.mpr e
    · intro w hw c
      exact Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun k _ => minimal hd hv hw c s k))
/-- The final criterion compares a joint choice of one itinerary per
    inventory state. An isolated replacement is itself a joint policy. -/
def dispatch (d : GInput p) (z : State p → ℝ) (f : Policy p) :=
  (∀ s, allowed d s (f s)) ∧
  (∀ g : Policy p, (∀ s, allowed d s (g s)) →
    (∑ s,gain d z s (g s)) ≤ ∑ s,gain d z s (f s)) ∧
  ∀ s a, allowed d s a → gain d z s a = gain d z s (f s) →
    lexKey (f s)=lexKey a ∨ List.Lex (· < ·) (lexKey (f s)) (lexKey a)
theorem independent (z : State p → ℝ) (f : Policy p) :
    dispatch d z f ↔ ∀ s, improvedOK d z s (f s) := by
  constructor
  · rintro ⟨ok,best,tie⟩ s
    refine ⟨ok s,?_⟩
    intro a ha
    refine ⟨?_,tie s a ha⟩
    by_contra! bad
    let g : Policy p := fun j => if j=s then a else f j
    have ready : ∀ j, allowed d j (g j) := by
      intro j
      by_cases h : j=s
      · subst j; simpa [g] using ha
      · simpa [g,h] using ok j
    have better : (∑ j,gain d z j (f j)) < ∑ j,gain d z j (g j) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : j=s
        · subst j; simpa [g] using bad.le
        · simp [g,h]
      · exact ⟨s,Finset.mem_univ _,by simpa [g] using bad⟩
    exact (not_lt_of_ge (best g ready)) better
  · intro h
    exact ⟨fun s => (h s).1,fun g hg => Finset.sum_le_sum (fun s _ => ((h s).2 _ (hg s)).1),
      fun s a ha => ((h s).2 a ha).2⟩

def score (d : GInput p) (x : GPlan p) (u : U p) (s : State p) :=
  let a := (x u).improved s
  (∑ c, immediate d true c (s c) (count a c) (total a c)) +
     d.discount*(x u).continuation (emptyState p)

def priorPolicy (d : GInput p) (x : GPlan p) (u : U p) :=
  if u.val=0 then d.policy else (x ⟨u.val-1,by omega⟩).improved

def legal (d : GInput p) (x : GPlan p) := ∀ u,
  lp d (priorPolicy d x u) u (x u).customer ∧
  (∀ s, (∀ a, allocationOK d a → allocationValue (x u).customer s a ≤ (x u).continuation s) ∧
    ∃ a, allocationOK d a ∧ allocationValue (x u).customer s a = (x u).continuation s) ∧
  (if u.val+1=p.updates then dispatch d (x u).continuation (x u).improved
   else ∀ s, improvedOK d (x u).continuation s ((x u).improved s))

theorem same (hd : (gold p).accepts d) : legal d x ↔ (gold p).feasible d x := by
  constructor
  · intro h u
    have best := (h u).2.2
    simp only [independent,ite_self] at best
    exact ⟨(lpEq hd).mp (h u).1,fun s => ⟨((h u).2.1 s).1,((h u).2.1 s).2,best s⟩⟩
  · intro h u
    refine ⟨(lpEq hd).mpr (h u).1,fun s => ⟨((h u).2 s).1,((h u).2 s).2.1⟩,?_⟩
    simp only [independent,ite_self]
    exact fun s => ((h u).2 s).2.2

theorem values (hd : (gold p).accepts d) (hx : (gold p).feasible d x) :
    (gold p).value d x = score d x := by
  funext u s
  have ja := ((hx u).2 s).2.2.1
  have normal := hd.2.2.2.2.2.2.2.2.2.2.1
  simp only [gold,WholeReference.model,score,gain,reset hd _ _ ja,← Finset.sum_mul,normal,one_mul]

def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := fun d => (gold p).accepts d
  feasible := legal
  observe := fun _ x => x
  value := score
  sense := .max

theorem terminal (hd : (gold p).accepts d) (hx : (gold p).feasible d x)
    (u : U p) (last : u.val+1=p.updates) (g : Policy p) (ok : ∀ s, allowed d s (g s)) :
    (∑ s,gain d (x u).continuation s (g s)) ≤ ∑ s, (original p).value d x u s := by
  have best := (((same hd).mpr hx) u).2.2
  rw [if_pos last] at best
  have e := best.2.1 g ok
  change _ ≤ ∑ s,score d x u s
  rw [← values hd hx]
  exact e
end Visits
open Visits WholeReference
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨x,(same hd).mpr h,rfl,(values hd h).symm⟩
  · exact fun d hd x h => ⟨x,(same hd).mp h,rfl,values hd ((same hd).mp h)⟩
end
#print axioms Visits.reset
#print axioms Visits.mass
#print axioms Visits.minimal
#print axioms Visits.lpEq
#print axioms Visits.independent
#print axioms Visits.values
#print axioms Visits.terminal
#print axioms effective

#check Visits.reset
#check Visits.mass
#check Visits.minimal
#check Visits.lpEq
#check Visits.independent
#check Visits.values
#check Visits.terminal
#check effective
