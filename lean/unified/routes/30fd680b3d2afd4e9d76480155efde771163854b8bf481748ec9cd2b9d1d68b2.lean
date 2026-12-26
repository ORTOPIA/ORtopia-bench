import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor
import Mathlib.Data.Real.Archimedean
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Algebra.Order.Floor
-- import Mathlib.Data.Real.Archimedean
open WholeReference
open scoped BigOperators
namespace PairTable
-- Refer to the actual finite enumerations used by this reference version.
-- Both names remain subject to Lean elaboration and kernel checking.
open Lean in
macro "refIds48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "ids"
open Lean in
macro "refPairs48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "pairs"
def pathPrice {p : Parameter} (d : Input p) (e : Edge p) : ℝ := match e with
  | (some i, some j) => d.insideCost i j
  | _ => 0
def rawPrice {p : Parameter} (d : Input p) (x : Plan p) (e : Edge p) :=
  (if e.1.map (fun i => (d.cluster i).val) != e.2.map (fun i => (d.cluster i).val)
   then d.road e.1 e.2 else pathPrice d e) * x e
theorem expand (p : Parameter) (d : Input p) (x : Plan p) :
    (gold p).value d x =
    P0048.total (rawPrice d x) (refPairs48 (none :: (refIds48 p.clients).map some)) := by rfl
open P0048
theorem splitTotal {α} (f : α → ℝ) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons a l ih => simp [total,ih,add_assoc]
theorem indexed {V} (w : V → ℝ) (n : Nat) (f : Fin n → V) :
    total w ((refIds48 n).map f) = ∑ i, w (f i) := by
  induction n with
  | zero =>
    change total w [] = _
    simp [total]
  | succ n ih =>
    change total w ((0 :: (refIds48 n).map Fin.succ).map f) = _
    rw [List.map_cons,total,List.map_map,ih,Fin.sum_univ_succ]
    rfl

theorem triangle {V} (w : V × V → ℝ) (n : Nat) (f : Fin n → V) :
    total w (refPairs48 ((refIds48 n).map f)) =
      ∑ i, ∑ j, if i < j then w (f i,f j) else 0 := by
  induction n with
  | zero =>
    change total w [] = _
    simp [total]
  | succ n ih =>
    change total w (refPairs48 ((0 :: (refIds48 n).map Fin.succ).map f)) = _
    rw [List.map_cons,List.map_map]
    let g := f ∘ Fin.succ
    change total w ((((refIds48 n).map g).map (fun j => (f 0,j))) ++ refPairs48 ((refIds48 n).map g)) = _
    rw [splitTotal,List.map_map,indexed,ih,Fin.sum_univ_succ]
    have h0 : ∀ i : Fin n, (0 : Fin (n+1)) < i.succ := fun i => Nat.succ_pos i.val
    simp only [Fin.sum_univ_succ (n := n),Fin.not_lt_zero,h0,Fin.succ_lt_succ_iff,
      if_false,if_true,zero_add,Function.comp_apply,g]
theorem cost (p : Parameter) (d : Input p) (x : Plan p) :
    (gold p).value d x = (submitted p).value d x := by
  rw [expand]
  let f : Fin p.clients → Vertex p := some
  change total (rawPrice d x) ((((refIds48 p.clients).map f).map (fun i => (none,i))) ++ refPairs48 ((refIds48 p.clients).map f)) = _
  rw [splitTotal,List.map_map,indexed,triangle]
  dsimp only [submitted]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases same : d.cluster i = d.cluster j
    · simp [rawPrice,pathPrice,f,same]
    · have diff : (d.cluster i).val ≠ (d.cluster j).val := fun h => same (Fin.ext h)
      simp [rawPrice,pathPrice,f,same,diff]
end PairTable
open WholeReference
private def oneEdge (p : GParam) (x : GPlan p) : GPlan p
  | (none,some i) => x (none,some i)
  | (some i,some j) => if i < j then x (some i,some j) else 0
  | _ => 0
private theorem restore (p : GParam) (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    ∀ i j, oneEdge p x (i,j) + oneEdge p x (j,i) = x (i,j) := by
  intro i j
  have he := h.1
  cases i <;> cases j
  · exact (zero_add _).trans (he none).1.symm
  · exact add_zero _
  · exact (zero_add _).trans ((he none).2 _)
  · next a b =>
      rcases lt_trichotomy a b with lt|eq|gt
      · simp [oneEdge,lt,not_lt_of_ge lt.le]
      · subst b; simp [oneEdge,(he (some a)).1]
      · simp [oneEdge,gt,not_lt_of_ge gt.le,(he (some b)).2 (some a)]

open Lean in
macro "refData48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "data"
open Lean in
macro "refMembers48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "members"
open Lean in
macro "refEdges48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "edges"
open Lean in
macro "refCeilr48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "ceilR"
open Lean in
macro "refClusterdemand48" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "clusterDemand"

namespace PairTable
open P0048
variable {p : GParam}
abbrev C (p : GParam) := Fin p.clients
abbrev G (p : GParam) := Fin p.clusters
def symmetric (x : Plan p) : Prop :=
  ∀ i, x (i,i) = 0 ∧ ∀ j, x (i,j) = x (j,i)
theorem memIds {n} (i : Fin n) : i ∈ refIds48 n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change i ∈ (0 :: (refIds48 n).map Fin.succ)
    refine Fin.cases ?_ (fun k => ?_) i
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,ih k,rfl⟩)

theorem memG (c : G p) (d : Input p) : c.val ∈ (refData48 d).clusters :=
  List.mem_map.mpr ⟨c,memIds c,rfl⟩
theorem getG (d : Input p) (c : ℕ) (h : c ∈ (refData48 d).clusters) :
    ∃ k : G p, k.val = c := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  exact ⟨i,hi⟩
theorem depot (i : C p) : (none,some i) ∈ refEdges48 p :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨some i,List.mem_map.mpr ⟨i,memIds i,rfl⟩,rfl⟩))

theorem mapPairs {α β : Type} (f : α → β) (l : List α) :
    refPairs48 (l.map f) = (refPairs48 l).map (Prod.map f f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons]
    change (l.map f).map (Prod.mk (f a)) ++ refPairs48 (l.map f) =
          (l.map (Prod.mk a) ++ refPairs48 l).map (Prod.map f f)
    rw [List.map_append,List.map_map,List.map_map,ih]
    rfl
theorem pairsEq {n} (i j : Fin n) :
    (i,j) ∈ refPairs48 (refIds48 n) ↔ i < j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change (i,j) ∈ ((refIds48 n).map Fin.succ).map (Prod.mk 0) ++
      refPairs48 ((refIds48 n).map Fin.succ) ↔ _
    rw [mapPairs]
    have hs : ∀ k : Fin n, k.succ ≠ 0 := fun k => ne_of_gt (show (0:Fin (n+1)) < k.succ from Nat.succ_pos _)
    have hs' : ∀ k : Fin n, (0:Fin (n+1)) ≠ k.succ := fun k => Ne.symm (hs k)
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [List.mem_map,Prod.map,hs,hs']
    · exact iff_of_true (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨b.succ,List.mem_map.mpr ⟨b,memIds b,rfl⟩,rfl⟩))) (Nat.succ_pos _)
    · simp [List.mem_map,Prod.map,hs,hs']
    · simp [List.mem_map,Prod.map,ih,hs,hs']

theorem edgeTest (i j : Vertex p) :
    (i,j) ∈ refEdges48 p ↔ match i,j with
      | none,some _ => True
      | some a,some b => a < b
      | _,_ => False := by
  change (i,j) ∈ ((refIds48 p.clients).map some).map (Prod.mk none) ++
    refPairs48 ((refIds48 p.clients).map some) ↔ _
  rw [mapPairs]
  cases i <;> cases j <;> simp [List.mem_map,Prod.map,pairsEq,memIds]

theorem filtered {α : Type} (f : α → ℝ) (b : α → Bool) (l : List α) :
    total f (l.filter b) = total (fun i => if b i then f i else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : b a <;> simp [List.filter,h,total,ih]

theorem counts {α : Type} (b : α → Bool) (n : ℕ) (f : Fin n → α) :
    (((refIds48 n).map f).filter b).length =
     ∑ i, if b (f i) then (1:ℕ) else 0 := by
  induction n with
  | zero => simp [show refIds48 0 = [] by rfl]
  | succ n ih =>
    change (((0 :: (refIds48 n).map Fin.succ).map f).filter b).length = _
    rw [List.map_cons,List.map_map,Fin.sum_univ_succ]
    cases h : b (f 0) <;> simp [List.filter,h,ih,Function.comp_apply,add_comm]

def card (d : Input p) (c : G p) := ∑ i, if d.cluster i = c then (1 : ℕ) else 0
theorem singleton (d : Input p) (c : G p) :
    (refData48 d).singleton c.val = decide (card d c = 1) := by
  have h := counts (fun i => (d.cluster i).val == c.val) p.clients id
  rw [List.map_id] at h
  change (((refIds48 p.clients).filter (fun i => (d.cluster i).val == c.val)).length == 1) = _
  apply Bool.eq_iff_iff.mpr
  simp [h,card,Fin.ext_iff]

theorem cardPos (d : Input p) (i : C p) : 1 ≤ card d (d.cluster i) := by
  have h := Finset.single_le_sum (f := fun k => if d.cluster k = d.cluster i then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa only [if_true,card] using h

theorem ceil (u : ℝ) (h : 0 ≤ u) : refCeilr48 u = (⌈u⌉₊ : ℝ) := by
  rw [natCast_ceil_eq_intCast_ceil h]
  have hq : ∃ k : ℤ, (k:ℝ) - 1 < u ∧ u ≤ (k:ℝ) := ⟨⌈u⌉,Int.ceil_eq_iff.mp rfl⟩
  change (if a : ∃ k : ℤ, (k:ℝ)-1 < u ∧ u ≤ (k:ℝ) then ((Classical.choose a : ℤ):ℝ) else 0) = _
  rw [dif_pos hq]
  exact congrArg Int.cast (Int.ceil_eq_iff.mpr (Classical.choose_spec hq)).symm

theorem factor (x : Plan p) (b : Edge p → Bool) (f : C p → Vertex p → ℝ)
    (dep : ∀ i, (if b (none,some i) then x (none,some i) else 0) = f i none)
    (both : ∀ i j, i < j → (if b (some i,some j) then x (some i,some j) else 0) =
        f i (some j) + f j (some i)) (diag : ∀ i, f i (some i) = 0) :
    total x ((refEdges48 p).filter b) = ∑ i, (f i none + ∑ j, f i (some j)) := by
  rw [filtered]
  let g : C p → Vertex p := some
  let w := fun e => if b e then x e else 0
  change total w ((((refIds48 p.clients).map g).map (fun i => (none,i))) ++
      refPairs48 ((refIds48 p.clients).map g)) = _
  rw [splitTotal,List.map_map,indexed,triangle,Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => dep i)
  · have h : ∀ i j, (if i < j then w (g i,g j) else 0) =
        (if i < j then f i (some j) else 0) + (if i < j then f j (some i) else 0) := by
      intro i j
      by_cases e : i < j
      · simp only [if_pos e]; exact both i j e
      · simp [e]
    simp only [h,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if i < j then f j (some i) else 0),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with e|e|e
    · simp [e,not_lt_of_ge e.le]
    · subst j; simp [diag]
    · simp [e,not_lt_of_ge e.le]

def outgoing (d : Input p) (x : Plan p) (s : G p → Prop) [DecidablePred s] : ℝ :=
    ∑ i, if s (d.cluster i) then x (none,some i) +
      ∑ j, if ¬s (d.cluster j) then x (some i,some j) else 0 else 0

def outer (d : Input p) (x : Plan p) (i : C p) :=
    x (none,some i) + ∑ j, if d.cluster i ≠ d.cluster j then x (some i,some j) else 0
def inner (d : Input p) (x : Plan p) (i : C p) :=
    ∑ j, if i ≠ j ∧ d.cluster i = d.cluster j then x (some i,some j) else 0
def classLoad (d : Input p) (c : G p) :=
    ∑ j, if d.cluster j = c then d.demand j else 0
theorem toClass (d : Input p) (c : G p) :
    (refData48 d).demand c.val = classLoad d c := by
  change total d.demand ((refIds48 p.clients).filter (fun j => (d.cluster j).val == c.val)) = _
  rw [filtered]
  have h := indexed (fun j => if (d.cluster j).val == c.val then d.demand j else 0) p.clients id
  rw [List.map_id] at h
  simpa [classLoad,Fin.ext_iff] using h

theorem cutSum (d : Input p) (x : Plan p) (hx : symmetric x)
    (s : ℕ → Bool) (t : G p → Prop) [DecidablePred t] (ht : ∀ i, s i.val = true ↔ t i) :
    total x ((refEdges48 p).filter (crosses (refData48 d) s)) = outgoing d x t := by
  let f : C p → Vertex p → ℝ := fun i j =>
    if t (d.cluster i) then match j with
      | none => x (none,some i)
      | some k => if ¬ t (d.cluster k) then x (some i,some k) else 0
    else 0
  rw [factor x _ f]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : t (d.cluster i) <;> simp [f,hi]
  · intro i
    change (if (false != s (d.cluster i).val) then _ else _) = _
    simp [f,ht]
  · intro i j _
    change (if (s (d.cluster i).val != s (d.cluster j).val) then _ else _) = _
    have hi := ht (d.cluster i)
    have hj := ht (d.cluster j)
    cases h : s (d.cluster i).val <;> cases k : s (d.cluster j).val <;>
      simp [h,k] at hi hj <;> simp [f,hi,hj,(hx (some i)).2 (some j)]
  · intro i
    by_cases h : t (d.cluster i) <;> simp [f,h]

theorem depotSum (x : Plan p) :
    total x ((refEdges48 p).filter (incident none)) = ∑ i, x (none,some i) := by
  let f : C p → Vertex p → ℝ := fun i j => if j = none then x (none,some i) else 0
  rw [factor x _ f] <;> simp [f,incident]

theorem clsEq (d : Input p) (i : Vertex p) :
    (refData48 d).cls i = i.map (fun a => (d.cluster a).val) := rfl
theorem depotEq (d : Input p) : (refData48 d).depot = none := rfl
theorem innerSum (d : Input p) (x : Plan p) (hx : symmetric x) (a : C p) :
    total x ((refEdges48 p).filter (fun e =>
      incident (some a) e && ((refData48 d).cls e.1 == some (d.cluster a).val) &&
        ((refData48 d).cls e.2 == some (d.cluster a).val))) = inner d x a := by
  let f : C p → Vertex p → ℝ := fun i j => if i = a then match j with
    | none => 0
    | some k => if a ≠ k ∧ d.cluster a = d.cluster k then x (some a,some k) else 0
    else 0
  rw [factor x _ f]
  · rw [Finset.sum_eq_single a]
    · simp [inner,f]
    · intro i _ hi
      simp [f,hi]
    · simp
  · intro i
    simp [f,incident,clsEq]
  · intro i j h
    by_cases hi : i = a
    · subst a
      by_cases he : d.cluster i = d.cluster j
      · simp [f,incident,clsEq,he,h.ne,h.ne',(hx (some i)).2 (some j),crosses,one,inSet]
      have ne : (d.cluster i).val ≠ (d.cluster j).val := fun e => he (Fin.ext e)
      simp [f,incident,clsEq,h.ne,h.ne',ne,Ne.symm ne,he,Ne.symm he]
    by_cases hj : j = a
    · subst a
      by_cases he : d.cluster i = d.cluster j
      · simp [f,incident,clsEq,he,h.ne,h.ne',(hx (some i)).2 (some j),crosses,one,inSet]
      have ne : (d.cluster i).val ≠ (d.cluster j).val := fun e => he (Fin.ext e)
      simp [f,incident,clsEq,h.ne,h.ne',ne,Ne.symm ne,he,Ne.symm he,(hx (some i)).2 (some j)]
    simp [f,incident,clsEq,hi,hj,Ne.symm hi,Ne.symm hj]
  · intro i
    by_cases h : i = a <;> simp [f,h]

theorem outerSum (d : Input p) (x : Plan p) (hx : symmetric x) (a : C p) :
    total x ((refEdges48 p).filter (fun e =>
      incident (some a) e && crosses (refData48 d) (one (d.cluster a).val) e)) = outer d x a := by
  let f : C p → Vertex p → ℝ := fun i j => if i = a then match j with
    | none => x (none,some i)
    | some k => if d.cluster a ≠ d.cluster k then x (some a,some k) else 0
    else 0
  rw [factor x _ f]
  · rw [Finset.sum_eq_single a]
    · simp [outer,f]
    · intro i _ hi
      simp [f,hi]
    · simp
  · intro i
    by_cases h : i = a
    · subst a; simp [f,incident,clsEq,crosses,one,inSet]
    simp [f,incident,h,Ne.symm h]
  · intro i j h
    by_cases hi : i = a
    · subst a
      by_cases he : d.cluster i = d.cluster j
      · simp [f,incident,clsEq,he,h.ne,h.ne',(hx (some i)).2 (some j),crosses,one,inSet]
      have ne : (d.cluster i).val ≠ (d.cluster j).val := fun e => he (Fin.ext e)
      simp [f,incident,clsEq,h.ne,h.ne',ne,Ne.symm ne,he,Ne.symm he,crosses,one,inSet]
    by_cases hj : j = a
    · subst a
      by_cases he : d.cluster i = d.cluster j
      · simp [f,incident,clsEq,he,h.ne,h.ne',(hx (some i)).2 (some j),crosses,one,inSet]
      have ne : (d.cluster i).val ≠ (d.cluster j).val := fun e => he (Fin.ext e)
      simp [f,incident,clsEq,h.ne,h.ne',ne,Ne.symm ne,he,Ne.symm he,(hx (some i)).2 (some j),crosses,one,inSet]
    simp [f,incident,hi,hj,Ne.symm hi,Ne.symm hj]
  · intro i
    by_cases h : i = a <;> simp [f,h]

def demand (d : Input p) (t : Finset (G p)) : ℝ :=
  ∑ i, if i ∈ t then classLoad d i else 0

def capacity (d : Input p) (x : Plan p) (t : Finset (G p)) : Prop :=
  ∃ k : ℕ, demand d t ≤ k*d.capacity ∧ outgoing d x (· ∈ t) ≥ 2*(k:ℝ)

theorem cap (d : Input p) (x : Plan p) (hx : symmetric x) (hd : (gold p).accepts d)
    (s : ℕ → Bool) (t : Finset (G p)) (ht : ∀ i, s i.val = true ↔ i ∈ t) :
    2 * refCeilr48 (total (refData48 d).demand ((refData48 d).clusters.filter s) /
      d.capacity) ≤ total x ((refEdges48 p).filter (crosses (refData48 d) s)) ↔
    capacity d x t := by
  have q : 0 < d.capacity := hd.1
  have nn : 0 ≤ demand d t := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    split
    · refine Finset.sum_nonneg (fun j _ => ?_)
      split
      · exact (hd.2.1 j).le
      · exact le_rfl
    · exact le_rfl
  have dem : total (refData48 d).demand ((refData48 d).clusters.filter s) = demand d t := by
    rw [filtered]
    change total _ ((refIds48 p.clusters).map Fin.val) = _
    rw [indexed]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ht,toClass]
  rw [dem,cutSum d x hx s (· ∈ t) ht,ceil _ (div_nonneg nn q.le)]
  constructor
  · exact fun h => ⟨_,(div_le_iff q).mp (Nat.le_ceil _),h⟩
  · rintro ⟨k,hk,hy⟩
    have m : ⌈demand d t/d.capacity⌉₊ ≤ k := Nat.ceil_le.mpr ((div_le_iff q).mpr hk)
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m) (by norm_num)) hy

theorem border (d : Input p) (x : Plan p) (hx : symmetric x) (c : G p) :
    total x ((refEdges48 p).filter (crosses (refData48 d) (one c.val))) =
      outgoing d x (· = c) :=
  cutSum d x hx _ _ (fun i => by simp [one,Fin.ext_iff])

theorem dome (d : Input p) (x : Plan p) (i : C p) :
    (if ext (refData48 d) (none,some i) then
      if dbl (refData48 d) (none,some i) then x (none,some i) = 0 ∨ x (none,some i) = 1 ∨ x (none,some i) = 2
      else x (none,some i) = 0 ∨ x (none,some i) = 1 else 0 ≤ x (none,some i)) ↔
    (if card d (d.cluster i) = 1 then x (none,some i) = 0 ∨ x (none,some i) = 1 ∨ x (none,some i) = 2
      else x (none,some i) = 0 ∨ x (none,some i) = 1) := by
  simp [ext,dbl,clsEq,depotEq,inSet,singleton]

theorem domi (d : Input p) (x : Plan p) (i j : C p) :
    (if ext (refData48 d) (some i,some j) then
      if dbl (refData48 d) (some i,some j) then x (some i,some j) = 0 ∨ x (some i,some j) = 1 ∨ x (some i,some j) = 2
      else x (some i,some j) = 0 ∨ x (some i,some j) = 1 else 0 ≤ x (some i,some j)) ↔
    (if d.cluster i ≠ d.cluster j then x (some i,some j) = 0 ∨ x (some i,some j) = 1
      else 0 ≤ x (some i,some j)) := by
  simp [ext,dbl,clsEq,depotEq,Fin.ext_iff]

theorem sameRows (d : Input p) (x : Plan p) (hx : symmetric x) (hd : (gold p).accepts d) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨dom,bal,deg,dep,cuts⟩
    refine ⟨hx,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      have h := (dome d x i).mp (dom _ (depot i))
      change ¬card d (d.cluster i) = 1 at hi
      rw [if_neg hi] at h
      exact h
    · rintro i j ⟨lt,ne⟩
      have h := (domi d x i j).mp (dom _ ((edgeTest _ _).mpr lt))
      rw [if_pos ne] at h
      exact h
    · intro i hi
      have h := (dome d x i).mp (dom _ (depot i))
      change card d (d.cluster i) = 1 at hi
      rw [if_pos hi] at h
      exact h
    · rintro i j ⟨lt,eq⟩
      have h := (domi d x i j).mp (dom _ ((edgeTest _ _).mpr lt))
      rw [if_neg (not_not.mpr eq)] at h
      exact h
    · intro i hi
      change 2 ≤ card d (d.cluster i) at hi
      have hs : (refData48 d).singleton (d.cluster i).val = false := by
        rw [singleton,decide_eq_false_iff_not]
        omega
      exact (innerSum d x hx i).symm.trans ((bal (some i) _ rfl hs).trans (outerSum d x hx i))
    · intro c
      exact (border d x hx c).symm.trans (deg _ (memG c d))
    · exact (depotSum x).symm.trans dep
    · intro t ht
      let s : ℕ → Bool := fun n => decide (∃ c ∈ t, c.val = n)
      have e : ∀ i, s i.val = true ↔ i ∈ t := by
        intro i
        simp only [s,decide_eq_true_eq]
        constructor
        · rintro ⟨k,hk,eq⟩
          exact (Fin.ext eq : k = i) ▸ hk
        · exact fun h => ⟨i,h,rfl⟩
      obtain ⟨c,hc⟩ := Finset.card_pos.mp ht
      exact (cap d x hx hd s t e).mp (cuts s ⟨_,memG c d,(e c).mpr hc⟩)
  · rintro ⟨_,⟨da,db⟩,dc,dd,bal,deg,dep,cuts⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨i,j⟩ mem
      have h := (edgeTest i j).mp mem
      cases i <;> cases j
      · exact False.elim h
      · next i =>
          apply (dome d x i).mpr
          split
          · exact dc _ (by assumption)
          · exact da _ (by assumption)
      · exact False.elim h
      · next i j =>
          apply (domi d x i j).mpr
          split
          · exact db i j ⟨h,by assumption⟩
          · exact dd i j ⟨h,not_not.mp (by assumption)⟩
    · intro i c hei he
      cases i
      · exact Option.noConfusion hei
      · next i =>
        change some (d.cluster i).val = some c at hei
        obtain rfl := Option.some.inj hei
        rw [singleton,decide_eq_false_iff_not] at he
        have hc := cardPos d i
        have h2 : 2 ≤ card d (d.cluster i) := by omega
        exact (innerSum d x hx i).trans ((bal i h2).trans (outerSum d x hx i).symm)
    · intro c hc
      obtain ⟨i,rfl⟩ := getG d c hc
      exact (border d x hx i).trans (deg i)
    · exact (depotSum x).trans dep
    · rintro s ⟨c,hc,hs⟩
      obtain ⟨i,rfl⟩ := getG d c hc
      let t := Finset.univ.filter (fun j : G p => s j.val = true)
      have e : ∀ j, s j.val = true ↔ j ∈ t := fun j => by simp [t]
      exact (cap d x hx hd s t e).mpr (cuts t (Finset.card_pos.mpr ⟨i,(e i).mp hs⟩))

theorem totalEq {α : Type} {f g : α → ℝ} (l : List α)
    (h : ∀ a ∈ l, f a = g a) : total f l = total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,total,h a (List.mem_cons_self _ _),ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

def matrix (x : Plan p) : Plan p :=
  fun e => oneEdge p x e + oneEdge p x e.swap

theorem matrixSymm (x : Plan p) : symmetric (matrix x) := by
  intro i
  constructor
  · cases i <;> simp [matrix,oneEdge]
  · intro j
    exact add_comm _ _

theorem onEdges (x : Plan p) (e : Edge p) (he : e ∈ refEdges48 p) : matrix x e = x e := by
  obtain ⟨i,j⟩ := e
  have h := (edgeTest i j).mp he
  cases i <;> cases j
  · exact False.elim h
  · exact add_zero _
  · exact False.elim h
  · next i j =>
      change i < j at h
      simp [matrix,oneEdge,h,not_lt_of_ge h.le]

theorem preserve (d : Input p) (x : Plan p) (feas : (gold p).feasible d x) :
    (gold p).feasible d (matrix x) ∧
    (gold p).observe d (matrix x) = (gold p).observe d x ∧
    (gold p).value d (matrix x) = (gold p).value d x := by
  have eq (b : Edge p → Bool) :
      total (matrix x) ((refData48 d).edges.filter b) = total x ((refData48 d).edges.filter b) :=
    totalEq _ (fun e he => onEdges x e (List.mem_filter.mp he).1)
  obtain ⟨dom,bal,deg,dep,cuts⟩ := feas
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro e he
    rw [onEdges x e he]
    exact dom e he
  · intro i c hi hc
    exact (eq _).trans ((bal i c hi hc).trans (eq _).symm)
  · intro c hc
    exact (eq _).trans (deg c hc)
  · exact (eq _).trans dep
  · intro t ht
    exact (cuts t ht).trans_eq (eq _).symm
  · funext e
    change (if e ∈ refEdges48 p then matrix x e else 0) = (if e ∈ refEdges48 p then x e else 0)
    split
    · exact onEdges x e (by assumption)
    · rfl
  · rw [expand,expand]
    apply totalEq
    intro e he
    unfold rawPrice
    rw [onEdges x e he]

/-- The submitted matrix stores both orientations. Record one copy of
    each unordered edge in the public graph. Neither feasibility nor
    the objective, raw variables, or the input domain change. -/
def recorded (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := (submitted p).Raw
  accepts := (submitted p).accepts
  feasible := (submitted p).feasible
  value := (submitted p).value
  observe := (gold p).observe
  sense := (submitted p).sense

theorem recover (d : Input p) (x : Plan p) (hx : (submitted p).feasible d x) :
    matrix ((recorded p).observe d x) = x := by
  funext e
  obtain ⟨i,j⟩ := e
  have eq (a b : Vertex p) : oneEdge p ((recorded p).observe d x) (a,b) = oneEdge p x (a,b) := by
    change oneEdge p (fun e => if e ∈ refEdges48 p then x e else 0) (a,b) = _
    cases a <;> cases b <;> simp [oneEdge,edgeTest]
    intro le
    rw [if_neg (not_lt_of_ge le)]
  unfold matrix
  simp only [Prod.swap_prod_mk,eq]
  exact restore p d x hx _ _
end PairTable
open PairTable

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (recorded p) := by
  apply PlanGraph.equivalentOfTransfers (a := gold p) (b := recorded p) rfl
  · intro d hd x hx
    obtain ⟨h,e,v⟩ := preserve d x hx
    exact ⟨matrix x,(sameRows d _ (matrixSymm x) hd).mp h,e,(cost p d (matrix x)).symm.trans v⟩
  · intro d hd x hx
    exact ⟨x,(sameRows d x hx.1 hd).mpr hx,rfl,cost p d x⟩
end
#print axioms PairTable.cap
#print axioms PairTable.sameRows
#print axioms PairTable.preserve
#print axioms PairTable.recover
#print axioms effective

#check effective

#check PairTable.cap
#check PairTable.sameRows
#check PairTable.preserve
#check PairTable.recover
#check effective
