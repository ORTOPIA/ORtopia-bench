import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
namespace EdgeObservation
open WholeReference PlanGraph Classical
open private vertices graph adjacent legal splits cutSize from WholeReference
open P0435 (b sumI sizeI refEdge cut inside)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {p : Parameter} {d : Input p}
theorem folded {α : Type} (f : α → Int) (l : List α) :
    l.foldr (fun i z => z + f i) 0 = sumI f l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [sumI,ih,add_comm]
theorem mapped {α β : Type} (f : α → β) (g : β → Int) (l : List α) :
    sumI g (l.map f) = sumI (fun i => g (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [sumI,ih]
theorem indexed (n : ℕ) (f : Fin n → Int) : sumI f (vertices n) = ∑ i, f i := by
  induction n with
  | zero => simp [vertices,sumI]
  | succ n ih => rw [vertices,sumI,mapped,ih,Fin.sum_univ_succ]
theorem filtered {α : Type} (f : α → Int) (g : α → Bool) (l : List α) :
    sumI f (l.filter g) = sumI (fun i => if g i then f i else 0) l := by
  induction l with
  | nil => rfl
  | cons i l ih => cases hg : g i <;> simp [sumI,hg,ih]
theorem sized {α : Type} (l : List α) : sizeI l = sumI (fun _ => 1) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [sizeI,List.length_cons,sumI] at ih ⊢
    change (↑l.length.succ : Int) = 1 + _
    rw [Nat.cast_succ,add_comm]
    exact congrArg (fun z : Int => 1 + z) ih
abbrev crosses (l : List (Edge p)) (i j : Vertex p) : Prop :=
  (i,j) ∈ l ∨ (j,i) ∈ l
def incident (i : Vertex p) (f : Vertex p → Int) (e : Edge p) :=
  if e.1 = i then f e.2 else if e.2 = i then f e.1 else 0
theorem count (l : List (Edge p)) (hd : l.Nodup) (ho : ∀ e ∈ l, e.1 < e.2)
    (i : Vertex p) (f : Vertex p → Int) :
    (∑ j, if crosses l i j then f j else 0) = sumI (incident i f) l := by
  induction l with
  | nil => simp [crosses,sumI]
  | cons e l ih =>
    have strict := ho e (List.mem_cons_self _ _)
    have rest : ∀ a ∈ l, a.1 < a.2 := fun a h => ho a (List.mem_cons_of_mem e h)
    have unique := (List.nodup_cons.mp hd).1
    have swap : (e.2,e.1) ∉ l := fun h => (not_lt_of_ge strict.le) (rest _ h)
    have split (j : Vertex p) :
        (if crosses (e::l) i j then f j else 0) =
        (if j = e.2 then (if e.1 = i then f j else 0) else 0) +
        (if j = e.1 then (if e.2 = i then f j else 0) else 0) +
        (if crosses l i j then f j else 0) := by
      rcases e with ⟨a,c⟩
      change a < c at strict
      by_cases ha : a = i
      · subst i
        by_cases hj : j = c
        · subst j
          simp [crosses,strict.ne,strict.ne',unique,swap]
        · simp [crosses,hj,Ne.symm hj,strict.ne,strict.ne']
      · by_cases hc : c = i
        · subst i
          by_cases hj : j = a
          · subst j
            simp [crosses,strict.ne,strict.ne',unique,swap]
          · simp [crosses,hj,Ne.symm hj,strict.ne,strict.ne']
        · simp [crosses,ha,Ne.symm ha,hc,Ne.symm hc]
    simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [ih (List.nodup_cons.mp hd).2 rest,sumI]
    by_cases hi : e.1 = i
    · subst i
      simp [incident,strict.ne']
    · simp [incident,hi]
theorem neighbors (ok : (model p).accepts d) (i : Vertex p) (f : Vertex p → Int) :
    sumI f ((graph d).neighbors i) = sumI (incident i f) d.edges := by
  dsimp only [graph]
  rw [filtered,indexed]
  simpa only [adjacent,decide_eq_true_eq,crosses] using count d.edges ok.1 ok.2.1 i f
theorem degree (ok : (model p).accepts d) (i : Vertex p) :
    sizeI ((graph d).neighbors i) =
      sumI (fun e : Edge p => if e.1 = i ∨ e.2 = i then 1 else 0) d.edges := by
  rw [sized,neighbors ok]
  apply congrArg (fun f => sumI f d.edges)
  funext e
  by_cases h : e.1 = i <;> simp [incident,h]
theorem rangeN (n : Nat) : sizeI (vertices n) = (n:Int) := by
  rw [sized,indexed]
  simp
theorem colors (l : List (Vertex p)) (a b' : Vertex p → Int) :
    (0 < sizeI l → sumI b' l ≤ sizeI l * sumI a l ∧ sumI a l ≤ 1) ↔
    sumI b' l ≤ sizeI l * sumI a l ∧ sumI a l ≤ 1 := by
  cases l with
  | nil => simp [sizeI,sumI]
  | cons i l =>
    have h : 0 < sizeI (i :: l) := by
      change 0 < (↑(i::l).length:Int)
      simp
    simp [h]
theorem isolate (l : List (Vertex p)) (a : Vertex p → Int) (z : Int) :
    (0 < sizeI l → sumI a l ≤ sizeI l * z) ↔ sumI a l ≤ sizeI l * z := by
  cases l with
  | nil => simp [sizeI,sumI]
  | cons i l =>
    have h : 0 < sizeI (i :: l) := by
      change 0 < (↑(i::l).length:Int)
      simp
    simp [h]
theorem edges (x : Plan p) (l : List (Edge p)) :
    (∀ e ∈ l, refEdge (x.selected e.1) (x.selected e.2) (x.retained e)) ↔
    sumI (fun e => b (x.retained e) * (if x.selected e.1 ≠ x.selected e.2 then 1 else 0)) l = 0 := by
  let w := fun e : Edge p => b (x.retained e) * (if x.selected e.1 ≠ x.selected e.2 then 1 else 0)
  have nonneg (f : List (Edge p)) : 0 ≤ sumI w f := by
    induction f with
    | nil => exact le_rfl
    | cons e f ih =>
      rw [sumI]
      apply add_nonneg _ ih
      dsimp [w,b]
      split <;> split <;> decide
  have ok (e : Edge p) : refEdge (x.selected e.1) (x.selected e.2) (x.retained e) ↔ w e = 0 := by
    dsimp [w]
    cases x.selected e.1 <;> cases x.selected e.2 <;> cases x.retained e <;> norm_num [refEdge,b]
  change _ ↔ sumI w l = 0
  induction l with
  | nil => simp [sumI]
  | cons i l ih =>
    rw [List.forall_mem_cons,ih,sumI,ok]
    have ht := nonneg l
    have hi : 0 ≤ w i := by simpa [sumI] using nonneg [i]
    omega
theorem excludedBit (a w : Bool) : (if w then 1-b a else b a) =
    (if a ≠ w then 1 else 0) := by cases a <;> cases w <;> decide
theorem active (z : Int) : 0 < z ↔ 1 ≤ z := by omega
theorem cutCount (d : Input p) (w : Vertex p → Bool) :
    (graph d).leLevel ((graph d).connectivity w)
      ((graph d).cutLevel (sizeI ((graph d).edges.filter (cut w)))) ↔
    match d.connectivity w with
    | .bottom => True
    | .finite a => a ≤ (↑(sumI (fun e => if w e.1 ≠ w e.2 then 1 else 0) d.edges) : ℝ)
    | .top => False := by
  dsimp only [graph]
  rw [sized,filtered]
  cases d.connectivity w <;> simp [cut]
theorem agree (ok : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [model,submitted]
  simp only [P0435.reference,P0435.global,P0435.localAdjacent,colors,isolate,edges,
    P0435.disjoint_conversion,excludedBit,cutCount]
  simp only [neighbors ok,degree ok]
  simp only [graph,rangeN,sized,filtered,indexed,inside,Bool.and_eq_true,
    decide_eq_true_eq,active,folded,incident,b,ge_iff_le,forall_and]
  have card : (∑ _i : Fin p.vertices, (1:Int)) = (p.vertices:Int) := by simp
  rw [card]
  constructor
  · rintro ⟨⟨ha,hb,⟨hcb,hca⟩,he,hf,hc⟩,⟨hn,hd⟩,hx,hr⟩
    exact ⟨ha,hb,hx,hn,hd,hca,hcb,he,hf,hr,hc⟩
  · rintro ⟨ha,hb,hx,hn,hd,hca,hcb,he,hf,hr,hc⟩
    exact ⟨⟨ha,hb,⟨hcb,hca⟩,he,hf,hc⟩,⟨hn,hd⟩,hx,hr⟩
theorem objective (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  dsimp only [model,submitted,P0435.refValue,graph,b]
  rw [folded]
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := (model p).observe}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(agree ok x).mp hx,rfl,(objective d x).symm⟩
  · intro d ok x hx
    exact ⟨x,(agree ok x).mpr hx,rfl,objective d x⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨2,1⟩
  let z : Input q := ⟨[(0,1)],fun _ => 0,
    fun w => if w 0 && w 1 then .finite 1 else .top⟩
  let a : Plan q := ⟨fun i => decide (i = 0),fun i => decide (i = 1),
    fun e => decide (e.1 = e.2)⟩
  have adm : (model q).accepts z := by
    refine ⟨by decide,by decide,?_⟩
    intro w hw
    refine ⟨fun i => decide (i = 0),?_,?_,?_⟩
    · cases h0 : w 0 <;> cases h1 : w 1 <;>
        norm_num [splits,Vertex,q,Fin.exists_fin_succ,h0,h1,Fin.succ_zero_eq_one] at hw ⊢
    · cases h0 : w 0 <;> cases h1 : w 1 <;>
        norm_num [cutSize,Vertex,q,z,Fin.exists_fin_succ,h0,h1,Fin.succ_zero_eq_one] at hw ⊢
    · intro t ht
      cases h0 : t 0 <;> cases h1 : t 1 <;>
        norm_num [splits,cutSize,Vertex,q,z,Fin.exists_fin_succ,h0,h1,Fin.succ_zero_eq_one] at ht ⊢
      all_goals simp [List.filter_cons,h0,h1,ht.1,ht.2]
  refine PlanGraph.candOnly (a := model q) (b := submitted q) z a adm ?_ ?_ (h q)
  · dsimp only [submitted,z,a,q]
    norm_num [q,Vertex,Edge,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.succ_zero_eq_one]
    all_goals intro w
    all_goals cases h0 : w 0 <;> cases h1 : w 1 <;> norm_num [h0,h1]
  · rintro ⟨y,_,hp,_⟩
    have bad := congrArg (fun b' : Plan q => b'.retained (0,0)) hp
    change false = true at bad
    contradiction
end
end EdgeObservation
#print axioms EdgeObservation.indexed
#print axioms EdgeObservation.count
#print axioms EdgeObservation.neighbors
#print axioms EdgeObservation.degree
#print axioms EdgeObservation.colors
#print axioms EdgeObservation.isolate
#print axioms EdgeObservation.edges
#print axioms EdgeObservation.cutCount
#print axioms EdgeObservation.agree
#print axioms EdgeObservation.objective
#print axioms EdgeObservation.operational
#print axioms EdgeObservation.separation
