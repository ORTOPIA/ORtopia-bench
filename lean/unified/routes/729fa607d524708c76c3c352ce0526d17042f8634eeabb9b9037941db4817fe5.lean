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
open Lean in
macro "refmoves" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "moves"
open Lean in
macro "refimmediate" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "immediate"
open Lean in
macro "refcoefficient" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "coefficient"
open Lean in
macro "refscore" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "score"
open Lean in
macro "refbest" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "best"
open Lean in
macro "refbaseData" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "baseData"
open Lean in
macro "refconsistency" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "consistency"
open Lean in
macro "refrealizedCost" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetContinuationScopes") "realizedCost"
open FleetContinuationScopes
open scoped BigOperators
namespace Dispatch
variable {p : GParam}
abbrev Send (p : GParam) := I p → I p → Mode p → ℕ
abbrev MapRule := WholeReference.DispatchRule
abbrev All (d : Input p) := ∀ l,d.allowed l = true
abbrev Legal (d : Input p) := refbaseData .supplied d ∧ All d
abbrev Valid (s : State p) := (∑ i,s i)=p.fleet
abbrev Move (s : State p) (v : Demand p) (a : Send p) :=
  (∀ i,(∑ j,∑ l,a i j l) = s i) ∧ ∀ i j l,a i j (some l) ≤ v i j l
def arrived (a : Send p) : State p := fun j => ∑ i,∑ l,a i j l
def lift (a : Send p) : Decision p :=
  ⟨a,arrived a,fun j q => decide (q.val < arrived a j)⟩
def actual (d : Input p) (t : ℕ) (a : Send p) :=
  ∑ i,∑ j,∑ l,d.cost t i j l * (a i j l:ℝ)
def total (d : Input p) (t : ℕ) (a : Send p) :=
  actual d t a + ∑ j,∑ q : Q p, if q.val < arrived a j then d.slope (t+1) j q else 0
def Opt (d : Input p) (t : ℕ) (s : State p) (v : Demand p) (a : Send p) :=
  Move s v a ∧ ∀ b, Move s v b → total d t a ≤ total d t b
theorem count {n m : ℕ} (hm : m ≤ n) :
    (∑ q : Fin n, if q.val < m then 1 else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<m then (1:ℕ) else 0),←Finset.sum_filter]
  have eq : (Finset.range n).filter (fun i => i<m)=Finset.range m := by
    ext; simp; omega
  simp [eq]
theorem cheapest {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℝ) (hf : Monotone f)
    (b : Fin n → Bool) (e : m=∑ i, if b i then 1 else 0) :
    (∑ i, if i.val<m then f i else 0) ≤ ∑ i,if b i then f i else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    let k : Fin (n+1) := ⟨min n m,by omega⟩
    have aux (i : Fin (n+1)) : (if i.val<m then f i else 0) -
        (if i.val<m then (1:ℝ) else 0)*f k ≤
        (if b i then f i else 0)-(if b i then (1:ℝ) else 0)*f k := by
      by_cases h : i.val<m
      · have le := hf (show i ≤ k from show i.val ≤ min n m by omega)
        cases he : b i <;> simp [h,he] <;> linarith
      · have le := hf (show k ≤ i from show min n m ≤ i.val by omega)
        cases he : b i <;> simp [h,he] <;> linarith
    have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => aux i)
    have a : (∑ i : Fin (n+1), if i.val<m then (1:ℝ) else 0) = m := by
      exact_mod_cast count hm
    have c : (∑ i : Fin (n+1), if b i then (1:ℝ) else 0) = m := by exact_mod_cast e.symm
    simpa only [Finset.sum_sub_distrib,←Finset.sum_mul,a,c,sub_le_sub_iff_right] using l
theorem valid {s : State p} {v : Demand p} {a : Send p} (h : Valid s) (e : Move s v a) :
    Valid (arrived a) := by
  unfold Valid arrived
  rw [Finset.sum_comm]
  simp only [e.1]
  exact h
theorem bound {s : State p} (h : Valid s) (j) : s j ≤ p.fleet :=
  (Finset.single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq h
theorem raised {s : State p} {v : Demand p} (d : Input p) (h : Valid s) (a : Send p)
    (e : Move s v a) : refmoves d s v (lift a) := by
  refine ⟨e.1,fun j => ⟨rfl,?_⟩,e.2⟩
  simp only [lift,decide_eq_true_eq]
  exact (count (bound (valid h e) j)).symm
theorem finite (d : Input p) (h : All d) (t : ℕ) (x : Decision p) :
    refscore .supplied d t x = ((actual d t x.send +
       ∑ j,∑ q, if x.segment j q then d.slope (t+1) j q else 0:ℝ):WithTop ℝ) := by
  have no : ¬ ∃ i j l, d.allowed l = false ∧ 0 < x.send i j (some l) := by
    rintro ⟨i,j,l,e,_⟩
    rw [h l] at e; contradiction
  exact if_neg no
theorem minScore (d : Input p) (hd : All d) (t : ℕ) (a : Send p) :
    refscore .supplied d t (lift a) = (total d t a:WithTop ℝ) := by
  rw [finite d hd]
  simp only [lift,total,decide_eq_true_eq]
theorem lower (d : Input p) (hd : Legal d) (t : ℕ) (ht : t<p.periods)
    (s : State p) (h : Valid s) (v : Demand p) (x : Decision p)
    (e : refmoves d s v x) : (total d t x.send:WithTop ℝ) ≤ refscore .supplied d t x := by
  rw [finite d hd.2,WithTop.coe_le_coe]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  have ok : Move s v x.send := ⟨e.1,e.2.2⟩
  exact cheapest (bound (valid h ok) j) _ (hd.1.2.2.2.1 t ht j) _
    ((e.2.1 j).1.trans (e.2.1 j).2)
theorem shrink (d : Input p) (hd : Legal d) (t : ℕ) (ht : t<p.periods)
    (s : State p) (h : Valid s) (v : Demand p) (x : Decision p)
    (e : refbest .supplied d t s v x) : Opt d t s v x.send ∧ arrived x.send=x.nextState := by
  refine ⟨⟨⟨e.1.1,e.1.2.2⟩,?_⟩,funext (fun j => (e.1.2.1 j).1)⟩
  intro b hb
  have y := (lower d hd t ht s h v x e.1).trans (e.2 _ (raised d h b hb))
  rw [minScore d hd.2,WithTop.coe_le_coe] at y
  exact y
theorem expand (d : Input p) (hd : Legal d) (t : ℕ) (ht : t<p.periods)
    (s : State p) (h : Valid s) (v : Demand p) (a : Send p)
    (e : Opt d t s v a) : refbest .supplied d t s v (lift a) := by
  refine ⟨raised d h a e.1,?_⟩
  intro x hx
  rw [minScore d hd.2]
  exact (WithTop.coe_le_coe.mpr (e.2 x.send ⟨hx.1,hx.2.2⟩)).trans (lower d hd t ht s h v x hx)
theorem unique (d : Input p) (hd : Legal d) (t : ℕ) (ht : t<p.periods)
    (s : State p) (h : Valid s) (v : Demand p) (hv : 0<d.mass t s v) (a b : Send p)
    (ea : Opt d t s v a) (eb : Opt d t s v b) : a=b :=
  (hd.1.2.2.2.2 t ht s h).2.2.2 v hv _ _ (expand d hd t ht s h v a ea)
    (expand d hd t ht s h v b eb)
abbrev Stage := WholeReference.Stage
abbrev Forecast (p : GParam) := ℕ → State p → ℝ
theorem stageRows (z : Stage p) (h : All z.data) (x : Decision p) (w : Forecast p) :
    (submitted p).feasible (Sum.inl z) (Sum.inl x,w) ↔ refmoves z.data z.state z.demand x := by
  simp only [submitted,Sum.inl.injEq,Sum.inl_ne_inr,false_and,false_implies,and_true,
    forall_eq',forall_const,exists_eq_left']
  constructor
  · rintro ⟨⟨f,e,c⟩,_⟩
    refine ⟨fun i => (f i).1,fun j => ⟨(congrFun e j).symm,?_⟩,fun i j l => ((f i).2 j l).1⟩
    exact_mod_cast (c j).symm
  · rintro ⟨f,e,c⟩
    refine ⟨?_,fun _ => trivial,fun _ => trivial⟩
    refine ⟨fun i => ⟨f i,fun j l => ⟨c i j l,fun ne => False.elim (ne (h l))⟩⟩,
      funext (fun j => (e j).1.symm),fun j => ?_⟩
    exact_mod_cast (e j).2.symm
theorem stageCost (z : Stage p) (h : All z.data) (x : Decision p) (w : Forecast p) :
    (submitted p).value (Sum.inl z) (Sum.inl x,w) = refscore .supplied z.data z.period x := by
  rw [finite z.data h]
  simp only [submitted,Sum.elim_inl,mul_ite,mul_one,mul_zero]
  rfl

def raw (a : Rule p) : MapRule p := fun t s v => (a.act t s v).send
def lifted (f : MapRule p) : Rule p := ⟨fun t s v => lift (f t s v)⟩
-- Rollout calls the partial unique dispatch map only after histories of positive mass.
-- The public staged data authorize all modes, and guarantee physical uniqueness at these calls.
def certificate (d : Input p) (f : MapRule p) (w : Forecast p) : ℕ → ℕ → State p → Prop
  | 0,t,s => w t s = 0
  | n+1,t,s =>
    (∀ v, 0 < d.mass t s v →
      (Opt d t s v (f t s v) ∧ ∀ b,Opt d t s v b → f t s v=b) ∧
      certificate d f w n (t+1) (arrived (f t s v))) ∧
    w t s = ∑' v,d.mass t s v*(actual d t (f t s v)+w (t+1) (arrived (f t s v)))
def value (d : Input p) (a : Rule p) : Forecast p :=
  fun t s => refrealizedCost d a (p.periods-t) t s
theorem forward (d : Input p) (hd : Legal d) (a : Rule p) (n t : ℕ)
    (ht : n+t=p.periods) (s : State p) (h : Valid s)
    (c : refconsistency .supplied d a n t s) :
    certificate d (raw a) (value d a) n t s := by
  induction n generalizing t s with
  | zero =>
    rw [certificate,value,show p.periods-t=0 by omega]
    rfl
  | succ n ih =>
    have time : t < p.periods := by omega
    change ∀ v, 0 < d.mass t s v → refbest .supplied d t s v (a.act t s v) ∧
      refconsistency .supplied d a n (t+1) (a.act t s v).nextState at c
    rw [certificate]
    constructor
    · intro v hv
      obtain ⟨e,r⟩ := c v hv
      obtain ⟨u,w⟩ := shrink d hd t time s h v _ e
      refine ⟨⟨u,fun b hb => unique d hd t time s h v hv _ b u hb⟩,?_⟩
      apply ih (t+1) (by omega) _ (valid h u.1)
      rw [w]
      exact r
    · unfold value
      rw [show p.periods-t=n+1 by omega]
      change (∑' v, d.mass t s v * (actual d t (raw a t s v)+
        refrealizedCost d a n (t+1) (a.act t s v).nextState)) = _
      apply tsum_congr
      intro v
      rcases ((hd.1.2.2.2.2 t time s h).1 v).eq_or_lt with z|z
      · rw [←z,zero_mul,zero_mul]
      · have w := (shrink d hd t time s h v _ (c v z).1).2
        unfold raw
        rw [w, show p.periods-(t+1)=n by omega]
theorem reverse (d : Input p) (hd : Legal d) (f : MapRule p) (w : Forecast p)
    (n t : ℕ) (ht : n+t=p.periods) (s : State p) (h : Valid s)
    (c : certificate d f w n t s) :
    refconsistency .supplied d (lifted f) n t s ∧ refrealizedCost d (lifted f) n t s=w t s := by
  induction n generalizing t s with
  | zero =>
    rw [certificate] at c
    exact ⟨trivial,c.symm⟩
  | succ n ih =>
    have time : t < p.periods := by omega
    rw [certificate] at c
    constructor
    · intro v hv
      obtain ⟨⟨e,_⟩,r⟩ := c.1 v hv
      exact ⟨expand d hd t time s h v _ e,(ih _ (by omega) _ (valid h e.1) r).1⟩
    · rw [c.2]
      change (∑' v,d.mass t s v * (actual d t (f t s v) +
        refrealizedCost d (lifted f) n (t+1) (arrived (f t s v)))) = _
      apply tsum_congr
      intro v
      rcases ((hd.1.2.2.2.2 t time s h).1 v).eq_or_lt with z|z
      · rw [←z,zero_mul,zero_mul]
      · obtain ⟨⟨e,_⟩,r⟩ := c.1 v z
        rw [(ih _ (by omega) _ (valid h e.1) r).2]
def faithful (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with
    feasible := fun z x => match z with
      | .inl _ => (submitted p).feasible z x
      | .inr d => ∃ f,x.1=Sum.inr f ∧ certificate d f x.2 p.periods 0 d.initial }
end Dispatch
open Dispatch
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (faithful p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=faithful p) rfl
  · intro z hd x h
    cases z with
    | inl u =>
      change Decision p at x
      have a : All u.data := hd.2
      let w : Forecast p := fun _ _ => 0
      exact ⟨(Sum.inl x,w),(stageRows u a x w).2 h,rfl,stageCost u a x w⟩
    | inr d =>
      change Rule p at x
      change Legal d at hd
      refine ⟨(Sum.inr (raw x),value d x),⟨raw x,rfl,
        forward d hd x p.periods 0 rfl _ hd.1.2.2.1 h⟩,rfl,?_⟩
      rfl
  · intro z hd x h
    cases z with
    | inl u =>
      obtain ⟨y,e,_⟩ := h.1 u rfl
      obtain ⟨a,w⟩ := x
      change a=Sum.inl y at e
      subst a
      have b : All u.data := hd.2
      exact ⟨y,(stageRows u b y w).1 h,rfl,(stageCost u b y w).symm⟩
    | inr d =>
      change Legal d at hd
      obtain ⟨a,w⟩ := x
      obtain ⟨f,e,g⟩ := h
      change a=Sum.inr f at e
      subst a
      obtain ⟨c,b⟩ := Dispatch.reverse d hd f w p.periods 0 rfl d.initial hd.1.2.2.1 g
      exact ⟨lifted f,c,rfl,congrArg (fun z : ℝ => (z:WithTop ℝ)) b⟩
end
#print axioms Dispatch.unique
#print axioms Dispatch.lower
#print axioms Dispatch.shrink
#print axioms Dispatch.stageCost
#print axioms Dispatch.stageRows
#print axioms Dispatch.forward
#print axioms Dispatch.reverse
#print axioms effective

#check effective

#check Dispatch.unique
#check Dispatch.lower
#check Dispatch.shrink
#check Dispatch.stageCost
#check Dispatch.stageRows
#check Dispatch.forward
#check Dispatch.reverse
#check effective
