import PlanGraph
import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace StageTree
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 4000
variable {p : Parameter} {d : Input p}
abbrev Node (p : Parameter) := Fin p.nNode
abbrev Holding (p : Parameter) := Node p → Fin p.nFacility → ℝ
def decode (d : Input p) (x : Plan p) : Plan p :=
  { x with
    threshold := fun n => if d.stage n = d.stages then 0 else x.threshold n
    excess := fun n => if n = d.root then 0 else x.excess n }
theorem retain (d : Input p) (x : Plan p) :
    (decode d x).acquire = x.acquire ∧ (decode d x).allocate = x.allocate ∧
    (∀ n, d.stage n ≠ d.stages → (decode d x).threshold n = x.threshold n) ∧
    (∀ n, n ≠ d.root → (decode d x).excess n = x.excess n) :=
  ⟨rfl,rfl,fun _ h => if_neg h,fun _ h => if_neg h⟩
def stock (d : Input p) (x : Plan p) : Holding p := fun n i =>
  ∑ m, if d.ancestor m n then (↑(x.acquire m i) : ℝ) else 0
theorem stockRoot (ok : (model p).accepts d) (x : Plan p) (i : Fin p.nFacility) :
    stock d x d.root i = (↑(x.acquire d.root i) : ℝ) := by
  unfold stock
  have ancestor := ok.2.2.2.2.2.2.2.1 d.root
  simp [ancestor]
theorem ancestorLe (ok : (model p).accepts d) (a n : Node p) (h : d.ancestor a n) :
    d.stage a ≤ d.stage n := by
  suffices ∀ k : ℕ, ∀ b : Node p, d.stage b ≤ k → d.ancestor a b → d.stage a ≤ d.stage b from
    this _ _ le_rfl h
  intro k
  induction k with
  | zero =>
    intro b hb _
    have hb' := (ok.2.2.2.2.2.1 b).1
    omega
  | succ k ih =>
    intro b hb ha
    rcases (ok.2.2.2.2.2.2.2.1 b a).mp ha with e|⟨ne,hp⟩
    · rw [e]
    · have hs := ok.2.2.2.2.2.2.1 b ne
      have := ih (d.parent b) (by omega) hp
      omega
theorem stockStep (ok : (model p).accepts d) (x : Plan p) (n : Node p)
    (ne : n ≠ d.root) (i : Fin p.nFacility) :
    stock d x n i = stock d x (d.parent n) i + (↑(x.acquire n i) : ℝ) := by
  have hs := ok.2.2.2.2.2.2.1 n ne
  have hn : ¬ d.ancestor n (d.parent n) := fun h => by
    have := ancestorLe ok _ _ h
    omega
  have aux : (∑ m, if m = n then (↑(x.acquire m i) : ℝ) else 0) = (↑(x.acquire n i) : ℝ) := by simp
  unfold stock
  rw [← aux,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases e : m = n
  · subst m
    have he := (ok.2.2.2.2.2.2.2.1 n n).mpr (.inl rfl)
    simp [he,hn]
  · have ha : d.ancestor m n ↔ d.ancestor m (d.parent n) := by
      simp [ok.2.2.2.2.2.2.2.1 n m,e,ne]
    simp [e,ha]
theorem unique (ok : (model p).accepts d) (x : Plan p) (u : Holding p)
    (hx : (submitted p).feasible d (x,u)) : u = stock d x := by
  have h0 := hx.2.2.1
  have hs := hx.2.2.2.1
  suffices ∀ k : ℕ, ∀ n : Node p, d.stage n ≤ k → ∀ i, u n i = stock d x n i from
    funext fun n => funext (this _ n le_rfl)
  intro k
  induction k with
  | zero =>
    intro n h _
    have := (ok.2.2.2.2.2.1 n).1
    omega
  | succ k ih =>
    intro n h i
    by_cases e : n = d.root
    · subst n
      exact (h0 i).trans (stockRoot ok x i).symm
    · have he := ok.2.2.2.2.2.2.1 n e
      rw [stockStep ok x _ e i,← ih (d.parent n) (by omega) i]
      exact hs n e i
theorem project (ok : (model p).accepts d) (x : Plan p)
    (hx : (submitted p).feasible d (x,stock d x)) : (model p).feasible d (decode d x) := by
  rcases hx with ⟨dem,cap,_,_,eta,nn,alloc,_⟩
  refine ⟨alloc,dem,cap,fun n h => if_pos h,if_pos rfl,?_⟩
  intro n ne
  have hs := ok.2.2.2.2.2.2.1 n ne
  have lim := (ok.2.2.2.2.2.1 n).2.1
  have prev : d.stage (d.parent n) ≠ d.stages := by omega
  dsimp only [decode]
  rw [if_neg ne,if_neg prev]
  exact ⟨nn n ne,sub_le_iff_le_add.mp (eta n ne)⟩
theorem recover (ok : (model p).accepts d) (x : Plan p) (hx : (model p).feasible d x) :
    (submitted p).feasible d (x,stock d x) ∧ decode d x = x := by
  rcases hx with ⟨alloc,dem,cap,leaf,root,eta⟩
  constructor
  · refine ⟨dem,cap,stockRoot ok x,stockStep ok x,fun n h => sub_le_iff_le_add.mpr (eta n h).2,
            fun n h => (eta n h).1,alloc,?_⟩
    intro n i
    change 0 ≤ stock d x n i
    refine Finset.sum_nonneg ?_
    intro m _
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · have e1 : (fun n => if d.stage n = d.stages then (0:ℝ) else x.threshold n) = x.threshold := by
      funext n
      split
      · exact (leaf n ‹_›).symm
      · rfl
    have e2 : (fun n => if n = d.root then (0:ℝ) else x.excess n) = x.excess := by
      funext n
      split
      · subst n
        exact root.symm
      · rfl
    unfold decode
    rw [e1,e2]
theorem value (ok : (model p).accepts d) (x : Plan p) :
    (model p).value d (decode d x) = (submitted p).value d (x,stock d x) := by
  let cost := fun n => (∑ i, d.maintain (d.stage n) i * stock d x n i) +
                        (∑ i, ∑ j, d.service (d.stage n) i j * x.allocate n i j)
  have root : cost d.root = ∑ n, if n = d.root then cost n else 0 := by simp
  dsimp only [model,decode,submitted]
  change _ = cost d.root + _
  rw [root,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  have lim := (ok.2.2.2.2.2.1 n).2.1
  have ep := ok.2.2.2.2.1
  by_cases isroot : n = d.root
  · subst n
    by_cases leaf : d.stage d.root = d.stages
    · simp [leaf,cost,ep,stock]
    · have lt : d.stage d.root < d.stages := by omega
      simp [leaf,lt,cost,ep,stock]
  · by_cases leaf : d.stage n = d.stages
    · simp [isroot,leaf,cost,stock]
      ring
    · have lt : d.stage n < d.stages := by omega
      simp [isroot,leaf,lt,cost,stock]
      ring
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => decode d x.1}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    obtain ⟨hv,hd⟩ := recover ok x hx
    have e := value ok x
    rw [hd] at e
    exact ⟨(x,stock d x),hv,hd,e.symm⟩
  · intro d ok y hy
    rcases y with ⟨x,u⟩
    have eq := unique ok x u hy
    subst u
    exact ⟨decode d x,project ok x hy,rfl,value ok x⟩
theorem separation : ¬ (∀ p, Equivalent (model p) (submitted p)) := by
  intro h
  let p : Parameter := ⟨1,1,1⟩
  let d : Input p := ⟨0,1,fun _ => 1,fun _ => 0,fun _ _ => True,fun _ => 1,
    fun _ _ => 0,fun _ _ => 1,fun _ _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0⟩
  let x : Plan p := ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ => 1,fun _ => 0⟩
  refine PlanGraph.candOnly (a := model p) (b := submitted p) d
    (x, fun _ _ => 0) ?_ ?_ ?_ (h p)
  · norm_num [model,d,p,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [submitted]
    norm_num [d,p,x,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have e := hy.2.2.2.1 d.root (by rfl)
    exact one_ne_zero e
end
end StageTree
#print axioms StageTree.retain
#print axioms StageTree.stockRoot
#print axioms StageTree.stockStep
#print axioms StageTree.ancestorLe
#print axioms StageTree.unique
#print axioms StageTree.project
#print axioms StageTree.recover
#print axioms StageTree.value
#print axioms StageTree.operational
#print axioms StageTree.separation
