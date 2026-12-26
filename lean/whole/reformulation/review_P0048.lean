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

theorem effective (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x ∧
    (gold p).value d (oneEdge p x) = (submitted p).value d x ∧
    ((submitted p).feasible d x →
      ∀ i j, oneEdge p x (i,j) + oneEdge p x (j,i) = x (i,j)) := by
  refine ⟨PairTable.cost p d x,?_,restore p d x⟩
  rw [PairTable.cost]
  dsimp only [submitted]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [oneEdge,h]
end
#print axioms effective
