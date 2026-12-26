import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Order.Filter.AtTopBot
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
-- import Mathlib.Data.Fintype.Sigma
-- import Mathlib.Data.Fintype.BigOperators
-- import Mathlib.Data.List.OfFn
-- import Mathlib.Algebra.BigOperators.Ring
-- import Mathlib.Order.Filter.AtTopBot
namespace Flights
open WholeReference Finset
variable {p : Parameter}
abbrev V (p : Parameter) := Fin p.sites
abbrev Kind (p : Parameter) := Task p ⊕ (V p × V p)
def key (e : Flight p) : Kind p :=
  match e.task with
  | none => .inr (e.startSite,e.endSite)
  | some h => .inl h
def copies (x : Plan p) : Kind p → ℕ
  | .inl _ => 1
  | .inr (i,j) => x i j
-- Fin indices represent the original occurrence numbers minus one.
abbrev Tag (x : Plan p) := Σ a : Kind p, Fin (copies x a)
abbrev Pos (z : Raw p) := Σ k : Drone p, Fin (z.schedule k).length
def leg (z : Raw p) (r : Pos z) : Flight p := (z.schedule r.1).get r.2
def mark (z : Raw p) (r : Pos z) := key (leg z r)
def numbered (z : Raw p) := ∃ σ : Pos z ≃ Tag z.empty, ∀ r, (σ r).1 = mark z r
theorem filterLen {α : Type} (s : List α) (f : α → Prop) :
    (s.filter fun a => decide (f a)).length = ∑ i : Fin s.length, if f (s.get i) then 1 else (0:ℕ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    change _ = ∑ i : Fin (s.length+1), _
    rw [Fin.sum_univ_succ]
    by_cases h : f a <;> simp [List.filter,h,ih,Nat.add_comm]
theorem total (z : Raw p) (f : Flight p → Prop) :
    countFlights z f = ∑ r : Pos z, if f (leg z r) then 1 else 0 := by
  unfold countFlights
  rw [← univ_sigma_univ,sum_sigma]
  exact sum_congr rfl fun k _ => filterLen (z.schedule k) f
theorem fiber (z : Raw p) (a : Kind p) :
    Fintype.card {r : Pos z // mark z r = a} = countFlights z (fun e => key e=a) := by
  rw [Fintype.card_of_subtype (univ.filter fun r : Pos z => mark z r=a) (by simp),total]
  trans ∑ r : Pos z,if mark z r = a then 1 else (0:ℕ)
  · simpa only [Nat.cast_id] using (sum_boole (α:=ℕ) (fun r : Pos z => mark z r = a) univ).symm
  · exact sum_congr rfl fun i _ => by unfold mark;split_ifs <;> rfl
theorem labels (z : Raw p) :
    numbered z ↔ ∀ a : Kind p, countFlights z (fun e => key e=a)=copies z.empty a := by
  constructor
  · rintro ⟨σ,hσ⟩ a
    rw [total]
    calc
      _ = ∑ t : Tag z.empty, if t.1=a then (1:ℕ) else 0 := by
        rw [← Equiv.sum_comp σ (fun t => if t.1=a then (1:ℕ) else 0)]
        exact sum_congr rfl fun r _ => by simp only [hσ,mark];split_ifs <;> rfl
      _ = copies z.empty a := by
        rw [← univ_sigma_univ,sum_sigma]
        rw [sum_eq_single a]
        · simp
        · intro b _ e; simp [e]
        · simp
  · intro h
    let f := fun a : Kind p => Fintype.equivFinOfCardEq ((fiber z a).trans (h a))
    exact ⟨(Equiv.sigmaFiberEquiv (mark z)).symm.trans (Equiv.sigmaCongrRight f),fun _ => rfl⟩
theorem loaded (h : Task p) : (fun e : Flight p => key e = .inl h) =
    (fun e : Flight p => e.task=some h) := by
  funext e;cases e with | mk a i j t => cases a <;> simp [key]
theorem emptyKey (i j : V p) : (fun e : Flight p => key e = .inr (i,j)) =
    (fun e : Flight p => e.task=none ∧ e.startSite=i ∧ e.endSite=j) := by
  funext e;cases e with | mk a u v t => cases a <;> simp [key]
theorem cover (z : Raw p) : numbered z ↔
    (∀ h : Task p,countFlights z (fun e => e.task=some h)=1) ∧
    (∀ i j,countFlights z (fun e => e.task=none ∧ e.startSite=i ∧ e.endSite=j)=z.empty i j) := by
  rw [labels]
  constructor
  · intro h
    exact ⟨fun t => by rw [← loaded];exact h (.inl t),
      fun i j => by rw [← emptyKey];exact h (.inr (i,j))⟩
  · rintro ⟨a,b⟩ (t|⟨i,j⟩)
    · rw [loaded];exact a t
    · rw [emptyKey];exact b i j
def ready (d : Input p) (e : Flight p) := 0 ≤ e.ready ∧
  match e.task with
  | none => e.startSite ≠ e.endSite
  | some h => d.origin h=e.startSite ∧ d.destination h=e.endSite ∧ d.release h ≤ e.ready
def after (d : Input p) (e : Flight p) := arrive d e + handle d e
def rows (d : Input p) (s : V p) (t : ℝ) {n : ℕ} (f : Fin n → Flight p) :=
  (∀ i, ready d (f i)) ∧
  (∀ i,i.val=0 → (f i).startSite=s ∧ t ≤ (f i).ready) ∧
  (∀ i j,j.val=i.val+1 → (f j).startSite=(f i).endSite ∧ after d (f i) ≤ (f j).ready)
theorem rowsCons (d : Input p) (s : V p) (t : ℝ) {n : ℕ} (f : Fin (n+1) → Flight p) :
    rows d s t f ↔ ready d (f 0) ∧ (f 0).startSite=s ∧ t ≤ (f 0).ready ∧
    rows d (f 0).endSite (after d (f 0)) (fun i => f (Fin.succ i)) := by
  simp only [rows,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,
    Nat.zero_ne_add_one,Nat.add_right_cancel_iff,forall_true_left,false_implies,true_implies,forall_const,true_and,and_true,implies_true]
  tauto
theorem afterNN {d : Input p} (hd : (gold p).accepts d) {e : Flight p} (h : 0 ≤ e.ready) :
    0 ≤ after d e := by
  have l : 0 ≤ handle d e := by unfold handle;split;exact hd.2.1;exact le_rfl
  exact add_nonneg (add_nonneg (add_nonneg h l)
    (div_nonneg (mul_nonneg (by norm_num) (hd.2.2.1 _ _)) hd.1.le)) l
theorem ordered {d : Input p} (hd : (gold p).accepts d) (s : V p) (t : ℝ) (ht : 0 ≤ t)
    {n : ℕ} (f : Fin n → Flight p) :
    legalSchedule d s t (List.ofFn f) ↔ rows d s t f := by
  induction n generalizing s t with
  | zero => simp [rows,legalSchedule]
  | succ n ih =>
    rw [List.ofFn_succ,legalSchedule,rowsCons]
    constructor
    · rintro ⟨a,b,c,k⟩
      have l := ht.trans b
      refine ⟨⟨l,?_⟩,a,b,(ih _ _ (afterNN hd l) _).mp k⟩
      cases h : (f 0).task <;> rw [h] at c
      · exact c.1
      · exact c
    · rintro ⟨⟨l,c⟩,a,b,k⟩
      refine ⟨a,b,?_,(ih _ _ (afterNN hd l) _).mpr k⟩
      cases h : (f 0).task <;> rw [h] at c
      · exact ⟨c,l⟩
      · exact c
theorem orderedList {d : Input p} (hd : (gold p).accepts d) (s : V p) (xs : List (Flight p)) :
    legalSchedule d s 0 xs ↔ rows d s 0 xs.get := by
  simpa only [List.ofFn_get] using ordered hd s 0 le_rfl xs.get
variable {d : Input p} {z : Raw p}
def src (d : Input p) : Kind p → V p := Sum.elim d.origin Prod.fst
def dst (d : Input p) : Kind p → V p := Sum.elim d.destination Prod.snd
theorem endpoints {e : Flight p} (h : ready d e) :
    src d (key e)=e.startSite ∧ dst d (key e)=e.endSite := by
  rcases e with ⟨a,i,j,t⟩
  cases a with
  | none => exact ⟨rfl,rfl⟩
  | some h' => exact ⟨h.2.1,h.2.2.1⟩
def planned (d : Input p) (z : Raw p) := ∀ k,rows d (d.home k) 0 (z.schedule k).get
theorem plannedReady (l : planned d z) (r : Pos z) : ready d (leg z r) := (l r.1).1 r.2
theorem marginal (h : numbered z) (g : Kind p → V p) (f : Flight p → V p)
    (good : ∀ r : Pos z,g (mark z r)=f (leg z r)) (v : V p) :
    countFlights z (fun e => f e=v) = ∑ a : Kind p, if g a=v then copies z.empty a else 0 := by
  obtain ⟨σ,b⟩ := h
  rw [total]
  calc
    _ = ∑ t : Tag z.empty,if g t.1=v then (1:ℕ) else 0 := by
      rw [← Equiv.sum_comp σ (fun t => if g t.1=v then (1:ℕ) else 0)]
      exact sum_congr rfl fun r _ => by rw [b,good];split_ifs <;> rfl
    _ = _ := by
      rw [← univ_sigma_univ,sum_sigma]
      apply sum_congr rfl
      intro a _
      by_cases e : g a=v <;> simp [e]
theorem arrivals (h : numbered z) (l : planned d z) (v : V p) :
    countFlights z (fun e => e.endSite=v) =
    countTasks (fun t => d.destination t=v) + ∑ i,z.empty i v := by
  rw [marginal h (dst d) Flight.endSite (fun r => (endpoints (plannedReady l r)).2) v,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine congrArg₂ Nat.add (sum_congr rfl (fun t _ => ?_)) ?_
  · simp only [dst,Sum.elim_inl,copies]; split_ifs <;> rfl
  · simp only [dst,Sum.elim_inr,copies,sum_ite_eq',mem_univ,if_true]
theorem departures (h : numbered z) (l : planned d z) (v : V p) :
    countFlights z (fun e => e.startSite=v) =
    countTasks (fun t => d.origin t=v) + ∑ j,z.empty v j := by
  rw [marginal h (src d) Flight.startSite (fun r => (endpoints (plannedReady l r)).1) v,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine congrArg₂ Nat.add (sum_congr rfl (fun t _ => ?_)) ?_
  · simp only [src,Sum.elim_inl,copies]; split_ifs <;> rfl
  · rw [sum_comm]
    simp only [src,Sum.elim_inr,copies,sum_ite_eq',mem_univ,if_true]
theorem nonneg (hd : (gold p).accepts d) {e : Flight p} (h : ready d e) :
    0 ≤ depart d e ∧ depart d e ≤ arrive d e := by
  have l : 0 ≤ handle d e := by unfold handle;split;exact hd.2.1;exact le_rfl
  exact ⟨add_nonneg h.1 l,le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (hd.2.2.1 _ _)) hd.1.le)⟩
theorem before (hd : (gold p).accepts d) (l : planned d z) (v : V p) (t : ℝ) (ht : t<0) :
    parked d z v t = d.initial v := by
  unfold parked
  rw [total,total]
  have h (r : Pos z) := nonneg hd (plannedReady l r)
  have a (r : Pos z) : ¬ arrive d (leg z r) ≤ t := not_le.mpr (ht.trans_le ((h r).1.trans (h r).2))
  have b (r : Pos z) : ¬ depart d (leg z r) ≤ t := not_le.mpr (ht.trans_le (h r).1)
  simp [a,b]
theorem eventual (hd : (gold p).accepts d) (h : numbered z) (l : planned d z) (v : V p) :
    ∃ T : ℝ,∀ t : ℝ,T ≤ t → parked d z v t = finalStock d z v := by
  let T := ∑ r : Pos z,arrive d (leg z r)
  refine ⟨T,?_⟩
  intro t ht
  have nn (r : Pos z) := nonneg hd (plannedReady l r)
  have A (r : Pos z) : arrive d (leg z r) ≤ t := by
    refine le_trans ?_ ht
    exact single_le_sum (f:=fun r => arrive d (leg z r)) (fun r _ => (nn r).1.trans (nn r).2) (mem_univ r)
  have B (r : Pos z) : depart d (leg z r) ≤ t := (nn r).2.trans (A r)
  have a : countFlights z (fun e => e.endSite=v ∧ arrive d e ≤ t) =
      countFlights z (fun e => e.endSite=v) := by
    rw [total,total]
    exact sum_congr rfl fun r _ => by simp only [A,and_true]; split_ifs <;> rfl
  have b : countFlights z (fun e => e.startSite=v ∧ depart d e ≤ t) =
      countFlights z (fun e => e.startSite=v) := by
    rw [total,total]
    exact sum_congr rfl fun r _ => by simp only [B,and_true]; split_ifs <;> rfl
  unfold parked finalStock
  rw [a,b,arrivals h l,departures h l]
  simp only [Nat.cast_add,Nat.cast_sum]
  ring
-- A line in the flight sequence has a unique label in H. Conversely each
-- label has a unique position, so a_h is the ready time at that position.
structure Itinerary (p : Parameter) where
  raw : Raw p
  route : Pos raw ≃ Tag raw.empty
def slot (x : Itinerary p) (h : Tag x.raw.empty) : Flight p := leg x.raw (x.route.symm h)
def stock (d : Input p) (x : Itinerary p) (v : V p) (t : ℝ) : ℤ :=
  (d.initial v:ℤ) +
    ((∑ h : Tag x.raw.empty, if (slot x h).endSite=v ∧ arrive d (slot x h) ≤ t then 1 else 0):ℕ) -
    ((∑ h : Tag x.raw.empty, if (slot x h).startSite=v ∧ depart d (slot x h) ≤ t then 1 else 0):ℕ)
theorem tally (x : Itinerary p) (P : Flight p → Prop) [DecidablePred P] :
    (∑ h : Tag x.raw.empty, if P (slot x h) then 1 else 0) = countFlights x.raw P := by
  rw [total,← Equiv.sum_comp x.route (fun h => if P (slot x h) then (1:ℕ) else 0)]
  exact sum_congr rfl fun r _ => by simp only [slot,Equiv.symm_apply_apply];split_ifs <;> rfl
theorem inventory (x : Itinerary p) (v : V p) (t : ℝ) :
    stock d x v t = parked d x.raw v t := by
  unfold stock parked
  rw [tally x (fun e => e.endSite=v ∧ arrive d e ≤ t),tally x (fun e => e.startSite=v ∧ depart d e ≤ t)]
def net (d : Input p) (z : Raw p) (v : V p) : ℤ :=
  (∑ h : Task p,((((if d.origin h=v then 1 else 0):ℕ):ℤ)-((if d.destination h=v then 1 else 0):ℕ)))+
    ∑ j,if j≠v then (z.empty v j:ℤ)-z.empty j v else 0
theorem balance (d : Input p) (z : Raw p) (v : V p) :
    finalStock d z v = (d.initial v:ℤ)-net d z v := by
  have h : (∑ j,if j≠v then (z.empty v j:ℤ)-z.empty j v else 0) =
      ∑ j,((z.empty v j:ℤ)-z.empty j v) := by
    apply sum_congr rfl
    intro j _
    by_cases e : j=v <;> simp [e]
  have a : (∑ t,if d.origin t=v then (1:ℕ) else 0) = countTasks (fun t => d.origin t=v) :=
    sum_congr rfl fun t _ => by split_ifs <;>rfl
  have b : (∑ t,if d.destination t=v then (1:ℕ) else 0) = countTasks (fun t => d.destination t=v) :=
    sum_congr rfl fun t _ => by split_ifs <;>rfl
  unfold finalStock net
  rw [h,← a,← b]
  simp only [Nat.cast_sum,sum_sub_distrib]
  ring
def cross (z : Raw p) (W : Finset (V p)) := ∑ i,∑ j,
  if i∈W ∧ j∉W then z.empty i j + z.empty j i else 0
theorem cutEq (z : Raw p) (W : Finset (V p)) :
    cross z W = ∑ i,∑ j, if (i∈W ∧ j∉W) ∨ (j∈W ∧ i∉W) then z.empty i j else 0 := by
  let C := fun i j => if i∈W ∧ j∉W then z.empty i j else 0
  let D := fun i j => if i∈W ∧ j∉W then z.empty j i else 0
  calc
    _ = ∑ i, ∑ j, (C i j + D i j) := by
      unfold cross
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        dsimp only [C,D];split_ifs <;>try simp
    _ = (∑ i,∑ j,C i j) + (∑ i,∑ j,D j i) := by
      simp only [sum_add_distrib]
      exact congrArg _ sum_comm
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j _
      by_cases a : i∈W <;> by_cases b : j∈W <;> simp [C,D,a,b]
def cutRules (d : Input p) (z : Raw p) :=
  ∀ W : Finset (V p), W.Nonempty → (∑ v ∈ W,d.initial v)=0 →
    (∃ h,d.origin h∈W ∨ d.destination h∈W) →
    (∀ h,d.origin h∈W ↔ d.destination h∈W) → 1 ≤ cross z W
theorem capacityCuts (d : Input p) (z : Raw p) : cutRules d z ↔ cuts d z := by
  constructor
  · intro h W n zero a b
    rw [← cutEq]
    exact h W n (sum_eq_zero zero) a b
  · intro h W n zero a b
    rw [cutEq]
    exact h W n (fun v hv => Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=d.initial) (fun _ _ => Nat.zero_le _) hv).trans zero.le)) a b
-- Public drone names correspond bijectively to K=(site, ordinal at site).
abbrev Fleet (d : Input p) := Σ v, Fin (d.initial v)
theorem fleet (hd : (gold p).accepts d) :
    ∃ e : Drone p ≃ Fleet d, ∀ k, (e k).1 = d.home k := by
  have card (v : V p) : Fintype.card {k : Drone p // d.home k=v} = d.initial v := by
    rw [← (hd.2.2.2 v).2]
    rw [Fintype.card_of_subtype (univ.filter fun k : Drone p => d.home k=v) (by simp)]
    simpa only [Nat.cast_id] using (sum_boole (α:=ℕ) (fun k => d.home k=v) univ).symm
  exact ⟨(Equiv.sigmaFiberEquiv d.home).symm.trans (Equiv.sigmaCongrRight
    (fun v => Fintype.equivFinOfCardEq (card v))), fun _ => rfl⟩
def terminal (d : Input p) (x : Itinerary p) (v : V p) :=
  (d.initial v:ℤ)-d.capacity v ≤ net d x.raw v ∧ net d x.raw v ≤ d.initial v ∧
    ∃ T : ℝ,∀ t : ℝ,T ≤ t → stock d x v t = (d.initial v:ℤ) - net d x.raw v
def valid (d : Input p) (x : Itinerary p) :=
  (∀ v,x.raw.empty v v=0) ∧ (∀ r,(x.route r).1=mark x.raw r) ∧ planned d x.raw ∧
  (∀ v t, 0 ≤ t → 0 ≤ stock d x v t ∧ stock d x v t ≤ d.capacity v) ∧
  (∀ v, terminal d x v) ∧ cutRules d x.raw
def cost (d : Input p) (z : Raw p) :=
  ∑ i,∑ j,if i≠j then d.distance i j*z.empty i j else 0
theorem objective (h : ∀ v,z.empty v v=0) : cost d z = (gold p).value d z := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j;simp [h]
  · rw [if_pos e]
theorem encode (hd : (gold p).accepts d) (h : (gold p).feasible d z) :
    ∃ x : Itinerary p,x.raw=z ∧ valid d x := by
  obtain ⟨a,b,c,k,t,u⟩ := h
  have q := (cover z).mpr ⟨k,t⟩
  obtain ⟨σ,g⟩ := q
  let x : Itinerary p := ⟨z,σ⟩
  have l : planned d z := fun i => (orderedList hd _ _).mp (c i)
  refine ⟨x,rfl,fun v => (a v).1,g,l,?_,?_,(capacityCuts d z).mpr b⟩
  · intro v t _
    rw [inventory]
    exact u v t
  · intro v
    have w := (a v).2
    rw [balance] at w
    change terminal d ⟨z,σ⟩ v
    unfold terminal
    refine ⟨by dsimp only;omega,by dsimp only;omega,?_⟩
    obtain ⟨T,m⟩ := eventual hd ⟨σ,g⟩ l v
    refine ⟨T,fun t ht => ?_⟩
    rw [inventory,← balance]
    exact m t ht
theorem decode (hd : (gold p).accepts d) {x : Itinerary p} (h : valid d x) :
    (gold p).feasible d x.raw := by
  obtain ⟨a,b,c,k,t,u⟩ := h
  obtain ⟨r,l⟩ := (cover x.raw).mp ⟨x.route,b⟩
  refine ⟨?_,(capacityCuts d x.raw).mp u,fun i => (orderedList hd _ _).mpr (c i),r,l,?_⟩
  · intro v
    refine ⟨a v,?_⟩
    rw [balance]
    obtain ⟨e,f,_⟩ := t v
    omega
  · intro v w
    by_cases h : 0 ≤ w
    · rw [← inventory]
      exact k v w h
    · rw [before hd c v w (lt_of_not_ge h)]
      exact ⟨Int.ofNat_zero_le _,Int.ofNat_le.mpr (hd.2.2.2 v).1⟩
def original (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Itinerary p
  accepts := fun _ => True
  feasible := valid
  observe := fun _ x => x.raw.empty
  value := fun d x => cost d x.raw
  sense := .min
end Flights
open Flights
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd z h
    obtain ⟨x,rfl,hx⟩ := encode hd h
    exact ⟨x,hx,rfl,objective hx.1⟩
  · intro d hd x h
    exact ⟨x.raw,decode hd h,rfl,(objective h.1).symm⟩
end
#print axioms Flights.fleet
#print axioms Flights.filterLen
#print axioms Flights.labels
#print axioms Flights.cover
#print axioms Flights.orderedList
#print axioms Flights.eventual
#print axioms Flights.inventory
#print axioms Flights.balance
#print axioms Flights.capacityCuts
#print axioms Flights.objective
#print axioms Flights.encode
#print axioms Flights.decode
#print axioms effective

#check Flights.fleet
#check Flights.filterLen
#check Flights.labels
#check Flights.cover
#check Flights.orderedList
#check Flights.eventual
#check Flights.inventory
#check Flights.balance
#check Flights.capacityCuts
#check Flights.objective
#check Flights.encode
#check Flights.decode
#check effective
