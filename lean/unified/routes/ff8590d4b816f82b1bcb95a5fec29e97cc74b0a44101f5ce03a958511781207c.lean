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
namespace Aid
open CompleteReliefEpigraph Finset
variable {p : Parameter} {d : Input p}
-- The public Chinese problem states this road property explicitly.
def roadOK (d : Input p) := ∀ e, 0 ≤ d.nominal e +
  ∑ l, min 0 ((d.available e l).lower-d.nominal e)
theorem foldLower (a : List ℝ) (z : ℝ) :
    a.foldl min z ≤ z ∧ ∀ y ∈ a, a.foldl min z ≤ y := by
  induction a generalizing z with
  | nil => simp
  | cons b a ih =>
    obtain ⟨h,k⟩ := ih (min z b)
    refine ⟨h.trans (min_le_left _ _),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · exact h.trans (min_le_right _ _)
    · exact k y h'
theorem limit (e : E p) : roadLower d e ≤ 0 ∧ ∀ t, 0 < d.volume t →
    roadLower d e ≤ (d.transport t e-d.holding t-d.shortage t)/d.volume t := by
  unfold roadLower
  refine ⟨(foldLower _ _).1,?_⟩
  intro t h
  apply (foldLower _ _).2
  exact List.mem_map.mpr ⟨t,List.mem_finRange t,if_pos h⟩
def floorP (d : Input p) (t : T p) := min 0 (d.procurement t - d.shortage t)
def bounded (d : Input p) (v : Scenario p) :=
  (∀ t i,-d.holding t ≤ v.balance t i ∧ v.balance t i ≤ d.shortage t ∧
    floorP d t ≤ v.procurement t i ∧ v.procurement t i ≤ 0 ∧
    v.balance t i+v.procurement t i ≤ d.procurement t) ∧
  (∀ e,roadLower d e ≤ v.origin e ∧ v.origin e ≤ 0 ∧
    roadLower d e ≤ v.destination e ∧ v.destination e ≤ 0) ∧
  ∀ t e,v.balance t (d.target e)-v.balance t (d.source e)+
    d.volume t*(v.origin e+v.destination e) ≤ d.transport t e
theorem dual (hd : supportOK d) (v : Scenario p) (hv : bounded d v) : dualOK d v := by
  refine ⟨fun t e => by linarith [hv.2.2 t e],?_,?_⟩
  · intro t i
    obtain ⟨a,b,c,k,e⟩ := hv.1 t i
    exact ⟨a,b,e,k,fun _ => c⟩
  · intro e
    obtain ⟨a,b,c,k⟩ := hv.2.1 e
    obtain ⟨_,l,r⟩ := hd.2.2.1 e
    exact ⟨b,k,fun _ => ⟨l.symm ▸ a,r.symm ▸ c⟩⟩
def clip (d : Input p) (v : Scenario p) : Scenario p :=
  {v with procurement := fun t i => max (floorP d t) (v.procurement t i)
          origin := fun e => max (roadLower d e) (v.origin e)
          destination := fun e => max (roadLower d e) (v.destination e)}
theorem clipOK (hd : supportOK d) (v : Scenario p) (hv : dualOK d v) :
    bounded d (clip d v) := by
  refine ⟨?_,?_,?_⟩
  · intro t i
    obtain ⟨a,b,c,g,_⟩ := hv.2.1 t i
    refine ⟨a,b,le_max_left _ _,max_le (min_le_left _ _) g,?_⟩
    dsimp only [clip]
    rw [← le_sub_iff_add_le']
    exact max_le ((min_le_right _ _).trans (sub_le_sub_left b _)) (by linarith)
  · intro e
    have a := (limit (d:=d) e).1
    exact ⟨le_max_left _ _,max_le a (hv.2.2 e).1,le_max_left _ _,max_le a (hv.2.2 e).2.1⟩
  · intro t e
    have pos := (hd.2.1 t).1
    dsimp only [clip]
    have l := (hv.2.1 t (d.source e)).1
    have r := (hv.2.1 t (d.target e)).2.1
    have h := (limit (d:=d) e).1
    have a := (hv.2.2 e).1
    have b := (hv.2.2 e).2.1
    rcases pos.eq_or_lt with z|z
    · rw [← z,zero_mul]
      have s := hv.1 t e
      rw [← z,zero_mul] at s; linarith
    have k := (le_div_iff z).mp ((limit (d:=d) e).2 t z)
    have kk : ∀ x : ℝ, x ≤ roadLower d e →
        v.balance t (d.target e)-v.balance t (d.source e)+d.volume t*x ≤ d.transport t e := by
      intro x hx
      linarith [mul_le_mul_of_nonneg_left hx z.le]
    rcases le_total (v.origin e) (roadLower d e) with r₁|r₁
    · apply kk
      rw [max_eq_left r₁]
      exact add_le_of_nonpos_right (max_le h b)
    rw [max_eq_right r₁]
    rcases le_total (v.destination e) (roadLower d e) with r₂|r₂
    · apply kk
      rw [max_eq_left r₂];exact add_le_of_nonpos_left a
    · rw [max_eq_right r₂]
      linarith [hv.1 t e]
theorem dominate (hd : supportOK d) (v : Scenario p) (hv : dualOK d v) (x : Plan p) :
    inner d x v ≤ inner d x (clip d v) := by
  have proc (t : T p) (i : I p) (l : L p) :
      max (floorP d t) (v.procurement t i) = v.procurement t i :=
    max_eq_right ((hv.2.1 t i).2.2.2.2 (Nat.zero_lt_of_lt l.isLt))
  have roads (e : E p) (l : L p) :
      max (roadLower d e) (v.origin e) = v.origin e ∧
      max (roadLower d e) (v.destination e) = v.destination e := by
    obtain ⟨_,a,b⟩ := hd.2.2.1 e
    obtain ⟨c,k⟩ := (hv.2.2 e).2.2 (Nat.zero_lt_of_lt l.isLt)
    rw [a] at c;rw [b] at k
    exact ⟨max_eq_right c,max_eq_right k⟩
  by_cases hz : 0<p.levels
  · let l : L p := ⟨0,hz⟩
    have e : clip d v=v := by
      have c : (fun t i => max (floorP d t) (v.procurement t i)) = v.procurement :=
        funext fun t => funext fun i => proc t i l
      have a : (fun e => max (roadLower d e) (v.origin e)) = v.origin :=
        funext fun e => (roads e l).1
      have b : (fun e => max (roadLower d e) (v.destination e)) = v.destination :=
        funext fun e => (roads e l).2
      unfold clip; rw [a,b,c]
    rw [e]
  · haveI : IsEmpty (L p) := ⟨fun l => hz (Nat.zero_lt_of_lt l.isLt)⟩
    have u : (univ : Finset (L p)) = ∅ := by ext l; exact isEmptyElim l
    simp only [inner,clip,u,sum_empty,sum_const_zero,sub_zero,add_zero,zero_add]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) (le_max_right _ _)) (hd.2.2.1 e).1
def cap (d : Input p) (q : IL p Bool) (y : EL p ℝ) (e : E p) (i : I p) :=
  d.nominal e + ∑ l,bit (q i l)*(y e l-d.nominal e)
theorem capPos (h : roadOK d) (q : IL p Bool) (y : EL p ℝ)
    (v : ∀ e l,(d.available e l).lower ≤ y e l) (e : E p) (i : I p) : 0 ≤ cap d q y e i := by
  apply (h e).trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro l _
  cases q i l
  · simp [bit,min_le_left]
  · simpa only [bit,if_true,one_mul] using (min_le_right (0:ℝ) _).trans
      (sub_le_sub_right (v e l) (d.nominal e))

-- Feasible recourse is needed also for interior realizations. The balance RHS
-- may be negative and the procurement bound here is the aggregate by site.
def response (d : Input p) (q : IL p Bool) (y : EL p ℝ) (D U : TI p ℝ) :=
  ∃ (a h u : TI p ℝ) (f : T p → E p → ℝ),
    (∀ t i,(∑ e,((if d.target e=i then f t e else 0)-(if d.source e=i then f t e else 0)))+
      a t i-h t i+u t i=D t i ∧ 0 ≤ a t i ∧ a t i ≤ U t i ∧ 0 ≤ h t i ∧ 0 ≤ u t i) ∧
    (∀ t e,0 ≤ f t e) ∧ ∀ e, (∑ t,d.volume t*f t e) ≤
      min (cap d q y e (d.source e)) (cap d q y e (d.target e))
theorem recourse (h : roadOK d) (q : IL p Bool) (y : EL p ℝ)
    (v : ∀ e l,(d.available e l).lower ≤ y e l) (D U : TI p ℝ)
    (hu : ∀ t i,0 ≤ U t i) : response d q y D U := by
  refine ⟨fun _ _ => 0,fun t i => max 0 (-D t i),fun t i => max 0 (D t i),fun _ _ => 0,?_,
    fun _ _ => le_rfl,?_⟩
  · intro t i
    refine ⟨?_,le_rfl,hu t i,le_max_left _ _,le_max_left _ _⟩
    simp
    rcases le_total (D t i) 0 with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)];ring
    · rw [max_eq_left (neg_nonpos.mpr h),max_eq_right h];ring
  · intro e
    simpa using le_min (capPos h q y v e (d.source e)) (capPos h q y v e (d.target e))

def gates (q a : Bool) (v lo hi w k z : ℝ) :=
  (0 ≤ w ∧ w ≤ 1 ∧ w ≤ bit q ∧ w ≤ bit a ∧ bit q + bit a - 1 ≤ w) ∧
  (lo*bit q ≤ k ∧ v+(bit q-1)*hi ≤ k ∧ k ≤ hi*bit q ∧ k ≤ v+(bit q-1)*lo) ∧
  (lo*w ≤ z ∧ v+(w-1)*hi ≤ z ∧ z ≤ hi*w ∧ z ≤ v+(w-1)*lo)
theorem gateRecover (q a : Bool) (v lo hi w k z : ℝ) :
    gates q a v lo hi w k z ↔ lo ≤ v ∧ v ≤ hi ∧ w=bit q*bit a ∧ k=bit q*v ∧ z=bit a*k := by
  have h : (0 ≤ w ∧ w ≤ 1 ∧ w ≤ bit q ∧ w ≤ bit a ∧ bit q + bit a - 1 ≤ w) ↔
      w=bit q*bit a := by
    cases q <;> cases a <;> simp [bit] <;> constructor
    all_goals first
      | rintro ⟨u,i,t,r,b⟩; linarith
      | intro e; repeat' first | constructor | linarith
  unfold gates
  rw [h]
  cases q <;> cases a <;> simp [bit] <;> constructor
  all_goals first
    | rintro ⟨r,⟨k₁,k₂,k₃,k₄⟩,u⟩; subst w; simp at u; obtain ⟨u₁,u₂,u₃,u₄⟩ := u
    | rintro ⟨r,i,j,m,t⟩; subst w
  all_goals simp_all <;> (repeat' first | constructor | linarith)
def adjust (r : Support) (b : Bool) (w : ℝ) :=
  r.lower*w + (r.upper-r.lower)*(bit b*w)
theorem adjusted (r : Support) (b : Bool) (w : ℝ) :
    adjust r b w = endpoint r b*w := by
  cases b <;> simp [adjust,endpoint,bit] <;> ring
-- Original adjusted_amount after the gate equalities. The objective is the
-- upper envelope over every scenario, not one selected response.
def amount (d : Input p) (x : Plan p) (v : Scenario p) :=
  (∑ i,∑ t,∑ l,adjust (d.demand t i l) (v.demandUpper t i l)
    (bit (v.hit i l)*v.balance t i-x.demandRate t i l)) +
  (∑ i,∑ t,x.stock t i*((∑ l,bit (v.hit i l)*v.balance t i)-v.balance t i)) -
  (∑ i,∑ l,adjust (d.usability i l) (v.useUpper i l)
    ((∑ t,x.stock t i*bit (v.hit i l)*v.balance t i)+x.usageRate i l)) +
  (∑ i,∑ t,∑ l,adjust (d.supply t i l) (v.supplyUpper t i l)
    (bit (v.hit i l)*v.procurement t i-x.supplyRate t i l)) +
  (∑ e,∑ l,adjust (d.available e l) (v.roadUpper e l)
    (bit (v.hit (d.source e) l)*v.origin e+bit (v.hit (d.target e) l)*v.destination e-x.roadRate e l)) +
  (∑ e,d.nominal e*(v.origin e-(∑ l,bit (v.hit (d.source e) l)*v.origin e))) +
  (∑ e,d.nominal e*(v.destination e-(∑ l,bit (v.hit (d.target e) l)*v.destination e))) -
  (∑ i,∑ l,bit (v.hit i l)*x.occurrenceRate i l)
theorem amountEq (d : Input p) (x : Plan p) (v : Scenario p) : amount d x v = inner d x v := by
  simp only [amount,adjusted,inner,mul_add,sum_add_distrib,add_assoc]
def original (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => supportOK d ∧ roadOK d
  feasible := fun d x =>
    (∀ i,(∀ t,0 ≤ x.stock t i) ∧ (∑ t,d.storing t*x.stock t i) ≤ d.space i*bit (x.opens i)) ∧
    roadOK d ∧
    (∀ q y,(∀ e l,(d.available e l).lower ≤ y e l) → ∀ D U,(∀ t i,0 ≤ U t i) → response d q y D U) ∧
    ∀ v,bounded d v → amount d x v ≤ x.allowance
  observe := fun _ x => x
  value := fun d x => (∑ i,d.openCost i*bit (x.opens i))+(∑ t,∑ i,d.acquisition t*x.stock t i)+
    (∑ t,∑ i,∑ l,((d.demand t i l).mean*x.demandRate t i l+(d.supply t i l).mean*x.supplyRate t i l))+
    (∑ i,∑ l,((d.usability i l).mean*x.usageRate i l+d.occurrence i l*x.occurrenceRate i l))+
    (∑ e,∑ l,(d.available e l).mean*x.roadRate e l)+x.allowance
  sense := .min
def publicRoads (p : Parameter) := { gold p with accepts := fun d => supportOK d ∧ roadOK d }
theorem same (hd : supportOK d) (h : roadOK d) (x : Plan p) :
    (gold p).feasible d x ↔ (original p).feasible d x := by
  constructor
  · rintro ⟨f,g,k⟩
    exact ⟨fun i => ⟨fun t => f t i,g i⟩,h,recourse h,fun v hv =>
      by rw [amountEq]; exact k v (dual hd v hv)⟩
  · rintro ⟨f,_,_,k⟩
    refine ⟨fun t i => (f i).1 t,fun i => (f i).2,?_⟩
    intro v hv
    have e := k (clip d v) (clipOK hd v hv)
    rw [amountEq] at e
    exact (dominate hd v hv x).trans e
end Aid
open Aid
theorem effective (p : GParam) : PlanGraph.Equivalent (publicRoads p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨x,(same hd.1 hd.2 x).mp hx,rfl,rfl⟩
  · intro d hd x hx
    exact ⟨x,(same hd.1 hd.2 x).mpr hx,rfl,rfl⟩
end
#print axioms CompleteReliefEpigraph.exactBinaryProduct
#print axioms Aid.gateRecover
#print axioms Aid.dual
#print axioms Aid.clipOK
#print axioms Aid.dominate
#print axioms Aid.recourse
#print axioms Aid.amountEq
#print axioms Aid.same
#print axioms effective


#check CompleteReliefEpigraph.exactBinaryProduct
#check Aid.gateRecover
#check Aid.dual
#check Aid.clipOK
#check Aid.dominate
#check Aid.recourse
#check Aid.amountEq
#check Aid.same
#check effective
