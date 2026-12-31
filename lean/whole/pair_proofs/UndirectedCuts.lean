import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
open WholeReference PlanGraph Classical P0048
open private data ids pairs edges members ceilR clusterDemand legal from WholeReference
open scoped BigOperators
namespace ClusterEdge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
set_option linter.unusedVariables false
variable {p : Parameter}
abbrev C (p : Parameter) := Fin p.clients
abbrev Z (p : Parameter) := Fin p.clusters

theorem totalMap {α β : Type} (f : β → ℝ) (g : α → β) (l : List α) :
    total f (l.map g) = total (fun i => f (g i)) l := by
  induction l <;> simp [total, *]

theorem totalAppend {α : Type} (f : α → ℝ) (l r : List α) :
    total f (l ++ r) = total f l + total f r := by
  induction l <;> simp [total, *,add_assoc]

theorem totalFilter {α : Type} (f : α → ℝ) (q : α → Bool) (l : List α) :
    total f (l.filter q) = total (fun i => if q i then f i else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : q a <;> simp [e,total,ih]

theorem idSum (n : Nat) (f : Fin n → ℝ) : total f (ids n) = ∑ i, f i := by
  induction n with
  | zero => simp [ids,total]
  | succ n ih => rw [ids,total,totalMap,ih,Fin.sum_univ_succ]

theorem allIds {n : Nat} (i : Fin n) : i ∈ ids n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [ids]
    | succ j => rw [ids];exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih j,rfl⟩)

theorem idsNodup (n : Nat) : (ids n).Nodup := by
  induction n with
  | zero => simp [ids]
  | succ n ih =>
    rw [ids,List.nodup_cons]
    exact ⟨by simp [List.mem_map,Fin.succ_ne_zero],ih.map (Fin.succ_injective n)⟩

theorem pairList {α β : Type} (f : α → β) (l : List α) :
    pairs (l.map f) = (pairs l).map (fun e => (f e.1,f e.2)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairs,ih,List.map_map,Function.comp_def]

theorem ascending (n : Nat) (i j : Fin n) : (i,j) ∈ pairs (ids n) ↔ i < j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [ids,pairs,pairList]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [List.mem_map, Prod.exists, (fun k : Fin n => Ne.symm (Fin.succ_ne_zero k)), Fin.succ_ne_zero,Fin.succ_pos,allIds,ih,
        Fin.succ_inj, Fin.succ_lt_succ_iff]

theorem tri (n : Nat) (f : Fin n × Fin n → ℝ) :
    total f (pairs (ids n)) = ∑ i, ∑ j, if i < j then f (i,j) else 0 := by
  induction n with
  | zero => simp [ids,pairs,total]
  | succ n ih =>
    rw [ids,pairs,pairList,totalAppend,totalMap,totalMap,totalMap,idSum,ih,Fin.sum_univ_succ]
    congr 1
    · simp [Fin.sum_univ_succ,Fin.succ_pos]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Fin.sum_univ_succ (fun j => if i.succ < j then f (i.succ,j) else 0)]
        simp [Fin.succ_lt_succ_iff]

theorem edgeTotal (f : Edge p → ℝ) : total f (edges p) =
    (∑ i, f (none,some i)) + ∑ i, ∑ j, if i < j then f (some i,some j) else 0 := by
  rw [edges,pairs,pairList,totalAppend,totalMap,totalMap,totalMap,idSum,tri]

-- Expand an undirected sum by assigning each contribution to its endpoint.
theorem orient {α : Type} [LinearOrder α] [Fintype α] (f g : α → α → ℝ)
    (zero : ∀ i, g i i = 0) (split : ∀ i j, i < j → f i j = g i j + g j i) :
    (∑ i, ∑ j, if i < j then f i j else 0) = ∑ i, ∑ j, g i j := by
  have e (i j : α) : (if i < j then f i j else 0) =
      (if i < j then g i j else 0) + (if i < j then g j i else 0) := by
    by_cases h : i < j <;> simp [h,split]
  simp only [e,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then g j i else 0),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with a|a|a
  · simp [a,not_lt.mpr a.le]
  · subst j; simp [zero]
  · simp [a,not_lt.mpr a.le]

theorem isEdge (a b : Vertex p) :
    (a,b) ∈ edges p ↔ match a,b with
      | none,some _ => True
      | some i,some j => i < j
      | _,_ => False := by
  cases a <;> cases b <;>
    simp [edges,pairs,pairList,List.mem_map,Prod.exists,allIds,ascending]

theorem singleton (d : Input p) (i : C p) :
    (data d).singleton (d.cluster i).val = true ↔
    ¬∃ j, j ≠ i ∧ d.cluster j = d.cluster i := by
  have mem (j : C p) : j ∈ members d (d.cluster i).val ↔ d.cluster j = d.cluster i := by
    simp [members,List.mem_filter,allIds,Fin.val_inj]
  change ((members d (d.cluster i).val).length == 1) = true ↔ _
  rw [beq_iff_eq,List.length_eq_one]
  constructor
  · rintro ⟨a,h⟩ ⟨j,n,e⟩
    have hi := (mem i).mpr rfl
    have hj := (mem j).mpr e
    simp only [h,List.mem_singleton] at hi hj
    exact n (hj.trans hi.symm)
  · intro h
    refine ⟨i,?_⟩
    have uniq (j) (hj : j ∈ members d (d.cluster i).val) : j = i :=
      Classical.byContradiction fun ne => h ⟨j,ne,(mem j).mp hj⟩
    have nd : (members d (d.cluster i).val).Nodup := (idsNodup p.clients).filter _
    have hi := (mem i).mpr rfl
    cases eq : members d (d.cluster i).val with
    | nil => rw [eq] at hi; contradiction
    | cons a l =>
      rw [eq] at nd uniq
      have he := uniq a (by simp)
      subst a
      cases l with
      | nil => rfl
      | cons b l =>
        have e := uniq b (by simp)
        subst b
        simp at nd

def sym (x : Plan p) := ∀ a b, x (a,b) = x (b,a)

-- Every filtered edge contributes once, assigned to exactly one endpoint.
theorem allocate (x : Plan p) (f : Edge p → Bool)
    (a : C p → ℝ) (g : C p → C p → ℝ)
    (dep : ∀ i, (if f (none,some i) then x (none,some i) else 0) = a i)
    (self : ∀ i, g i i = 0)
    (cs : ∀ i j, i < j → (if f (some i,some j) then x (some i,some j) else 0) =
      g i j + g j i) :
    total x ((edges p).filter f) = ∑ i, (a i + ∑ j, g i j) := by
  rw [totalFilter,edgeTotal,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => dep i)
    (orient (fun i j => if f (some i,some j) then x (some i,some j) else 0) g self cs)

theorem cut (d : Input p) (x : Plan p) (s : Nat → Bool) (hx : sym x) :
    total x ((data d).edges.filter (crosses (data d) s)) =
      ∑ i, if s (d.cluster i).val then x (none,some i) +
        ∑ j, if ¬ s (d.cluster j).val = true then x (some i,some j) else 0 else 0 := by
  change total x ((edges p).filter (crosses (data d) s)) = _
  rw [allocate x (crosses (data d) s)
    (fun i => if s (d.cluster i).val then x (none,some i) else 0)
    (fun i j => if s (d.cluster i).val = true ∧ ¬ s (d.cluster j).val = true then
      x (some i,some j) else 0)]
  · exact Finset.sum_congr rfl fun i _ => by cases e : s (d.cluster i).val <;> simp [e]
  · intro i
    cases e : s (d.cluster i).val <;> simp [crosses,data,inSet,e]
  · intro i; simp
  · intro i j hij
    rw [hx (some j) (some i)]
    cases u : s (d.cluster i).val <;> cases v : s (d.cluster j).val <;>
      simp [crosses,data,inSet,u,v]

-- Degree for one specified client via a symmetric predicate on edges.
theorem incidentSum (x : Plan p) (hx : sym x) (u : C p) (f : Edge p → Bool)
    (a : ℝ) (b : C p → ℝ)
    (dep : ∀ i, (if f (none,some i) then x (none,some i) else 0) = if i = u then a else 0)
    (self : b u = 0)
    (left : ∀ j, u ≠ j → (if f (some u,some j) then x (some u,some j) else 0) = b j)
    (right : ∀ i, i ≠ u → (if f (some i,some u) then x (some i,some u) else 0) = b i)
    (other : ∀ i j, i ≠ u → j ≠ u → f (some i,some j) = false) :
    total x ((edges p).filter f) = a + ∑ j, b j := by
  rw [allocate x f (fun i => if i = u then a else 0)
    (fun i j => if i = u then b j else 0) dep]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro i _ ne; simp [ne]
    · simp
  · intro i; split
    · subst i; exact self
    · rfl
  · intro i j lt
    by_cases h : i = u
    · subst i
      simpa [ne_of_gt lt] using left j (ne_of_lt lt)
    by_cases k : j = u
    · subst j; simpa [h] using right i h
    simp [h,k,other i j h k]

theorem insideDegree (d : Input p) (x : Plan p) (hx : sym x) (u : C p) :
    total x ((data d).edges.filter (fun e => incident (some u) e &&
      ((data d).cls e.1 == some (d.cluster u).val) && ((data d).cls e.2 == some (d.cluster u).val))) =
    ∑ j, if j ≠ u ∧ d.cluster j = d.cluster u then x (some u,some j) else 0 := by
  rw [← zero_add (∑ j, if j ≠ u ∧ d.cluster j = d.cluster u then x (some u,some j) else 0)]
  apply incidentSum x hx u
  · intro i; simp [data]
  · simp
  · intro j hj; simp [incident,data,Fin.val_inj,Ne.symm hj]
  · intro i hi; rw [hx (some i) (some u)]; simp [incident,data,Fin.val_inj,hi]
  · intro i j hi hj; simp [incident,Ne.symm hi,Ne.symm hj]

theorem outsideDegree (d : Input p) (x : Plan p) (hx : sym x) (u : C p) :
    total x ((data d).edges.filter (fun e => incident (some u) e &&
      crosses (data d) (one (d.cluster u).val) e)) =
    x (none,some u) + ∑ j, if d.cluster j ≠ d.cluster u then x (some u,some j) else 0 := by
  apply incidentSum x hx u
  · intro i
    by_cases h : i = u
    · subst i; simp [data,crosses,incident,inSet,one]
    · simp [incident,h,Ne.symm h]
  · simp
  · intro j hj
    by_cases h : d.cluster j = d.cluster u <;>
      simp [incident,data,crosses,inSet,one,Fin.val_inj,h]
  · intro i hi
    rw [hx (some i) (some u)]
    by_cases h : d.cluster i = d.cluster u <;>
      simp [incident,data,crosses,inSet,one,Fin.val_inj,h]
  · intro i j hi hj; simp [incident,Ne.symm hi,Ne.symm hj]

theorem depotDegree (d : Input p) (x : Plan p) :
    total x ((data d).edges.filter (incident (data d).depot)) = ∑ i, x (none,some i) := by
  simp [data,totalFilter,edgeTotal,incident]

theorem fee (d : Input p) (x : Plan p) :
    (WholeReference.model p).value d x = (submitted p).value d x := by
  dsimp only [WholeReference.model,refValue,data,submitted]
  rw [edgeTotal]
  simp [P0048.ext,Fin.val_inj]

theorem charges (d : Input p) (i : Z p) :
    clusterDemand d i.val = ∑ j, if d.cluster j = i then d.demand j else 0 := by
  simp [clusterDemand,members,totalFilter,idSum,Fin.val_inj]

def family (p : Parameter) (s : Nat → Bool) : Finset (Z p) :=
  Finset.univ.filter fun c => s c.val

theorem inClusters (d : Input p) (k : Nat) :
    k ∈ (data d).clusters ↔ ∃ i : Z p, i.val = k := by
  simp [data,List.mem_map,allIds]

theorem demandSum (d : Input p) (s : Nat → Bool) :
    total (data d).demand ((data d).clusters.filter s) =
      ∑ k ∈ family p s, ∑ i, if d.cluster i = k then d.demand i else 0 := by
  change total (clusterDemand d) (((ids p.clusters).map Fin.val).filter s) = _
  rw [totalFilter,totalMap,idSum]
  simp only [charges,family,Finset.sum_filter]

theorem ceilTest (q w c : ℝ) (hq : 0 ≤ q) (hc : 0 < c) :
    2 * ceilR (q / c) ≤ w ↔
    ∃ n : Nat, q ≤ (n:ℝ) * c ∧ q > ((n:ℝ)-1) * c ∧ w ≥ 2 * (n:ℝ) := by
  have ex : ∃ k : Int, (k:ℝ)-1 < q / c ∧ q / c ≤ (k:ℝ) :=
    ⟨⌈q / c⌉,by linarith [Int.ceil_lt_add_one (q/c)],Int.le_ceil _⟩
  rw [ceilR,dif_pos ex]
  let k := Classical.choose ex
  obtain ⟨lo,hi⟩ := Classical.choose_spec ex
  change (k:ℝ)-1 < q / c at lo
  change q / c ≤ (k:ℝ) at hi
  change 2 * (k:ℝ) ≤ w ↔ _
  constructor
  · intro h
    have hn : 0 ≤ k := by exact_mod_cast (div_nonneg hq hc.le).trans hi
    refine ⟨k.toNat,?_⟩
    rw [show (k.toNat : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hn]
    exact ⟨(div_le_iff hc).mp hi,(lt_div_iff hc).mp lo,h⟩
  · rintro ⟨n,hk,hg,h⟩
    have sub := (lt_div_iff hc).mpr hg
    have a : (k:ℝ) < (n:ℝ)+1 := by linarith [(div_le_iff hc).mpr hk]
    have b : k < (n:Int)+1 := by exact_mod_cast a
    have le : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ (n:Int) by omega)
    linarith

def cutRow (d : Input p) (x : Plan p) (U : Finset (Z p)) : Prop :=
  let q := ∑ c ∈ U, ∑ i, if d.cluster i = c then d.demand i else 0
  ∃ n : Nat, q ≤ (n:ℝ)*d.capacity ∧ q > ((n:ℝ)-1)*d.capacity ∧
    (∑ i, if d.cluster i ∈ U then x (none,some i) +
      ∑ j, if ¬d.cluster j ∈ U then x (some i,some j) else 0 else 0) ≥ 2 * (n:ℝ)

theorem capacity {d : Input p} (ok : (WholeReference.model p).accepts d)
    (x : Plan p) (hx : sym x) (s : Nat → Bool) :
    2 * (data d).ceilR (total (data d).demand ((data d).clusters.filter s) / (data d).Q) ≤
      total x ((data d).edges.filter (crosses (data d) s)) ↔ cutRow d x (family p s) := by
  rw [cut _ _ _ hx,demandSum]
  refine (ceilTest _ _ _ ?_ ok.1).trans ?_
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split
    · exact (ok.2.1 j).le
    · exact le_refl _
  · simp only [cutRow,family,Finset.mem_filter,Finset.mem_univ,true_and]

theorem subsets (d : Input p) (s : Nat → Bool) :
    (∃ h, h ∈ (data d).clusters ∧ s h = true) ↔ 0 < (family p s).card := by
  rw [Finset.card_pos]
  simp only [inClusters, family,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,⟨i,rfl⟩,yes⟩; exact ⟨i,yes⟩
  · rintro ⟨i,yes⟩; exact ⟨_,⟨i,rfl⟩,yes⟩

theorem allCuts (U : Finset (Z p)) : ∃ s, family p s = U := by
  refine ⟨fun k => decide (∃ i ∈ U, i.val = k), ?_⟩
  ext i; simp [family,Fin.val_inj]

theorem individual (d : Input p) (x : Plan p) (hx : sym x) (k : Z p) :
    total x ((data d).edges.filter (crosses (data d) (one k.val))) =
      ∑ i, if d.cluster i = k then x (none,some i) +
        ∑ j, if d.cluster j ≠ k then x (some i,some j) else 0 else 0 := by
  rw [cut _ _ _ hx]
  simp only [one,beq_iff_eq,Fin.val_inj,Ne]

theorem depDomain (d : Input p) (x : Plan p) (i : C p) :
    (if P0048.ext (data d) (none,some i) then
      if dbl (data d) (none,some i) then x (none,some i) = 0 ∨ x (none,some i) = 1 ∨ x (none,some i) = 2
      else x (none,some i) = 0 ∨ x (none,some i) = 1
     else 0 ≤ x (none,some i)) ↔
    x (none,some i) = 0 ∨ x (none,some i) = 1 ∨
      (¬∃ j, j ≠ i ∧ d.cluster j = d.cluster i) ∧ x (none,some i) = 2 := by
  rw [← singleton]
  have first : P0048.ext (data d) (none,some i) = true := by simp [P0048.ext,data]
  have second : dbl (data d) (none,some i) = (data d).singleton (d.cluster i).val := by
    simp [dbl,data,inSet]
  rw [first,second]
  cases (data d).singleton (d.cluster i).val <;> simp

theorem clientDomain (d : Input p) (x : Plan p) (i j : C p) :
    (if P0048.ext (data d) (some i,some j) then
      if dbl (data d) (some i,some j) then x (some i,some j) = 0 ∨ x (some i,some j) = 1 ∨ x (some i,some j) = 2
      else x (some i,some j) = 0 ∨ x (some i,some j) = 1
     else 0 ≤ x (some i,some j)) ↔
    (if d.cluster i = d.cluster j then 0 ≤ x (some i,some j)
      else x (some i,some j) = 0 ∨ x (some i,some j) = 1) := by
  by_cases h : d.cluster i = d.cluster j <;> simp [data,dbl,P0048.ext,Fin.val_inj,h]

theorem matchRows {d : Input p} (ok : (WholeReference.model p).accepts d) (x : Plan p)
    (hx : sym x) (diag : ∀ i, x (i,i) = 0) :
    (WholeReference.model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨dom,ep,deg,dep,cuts⟩
    refine ⟨hx,diag,fun i => (depDomain d x i).mp (dom _ ((isEdge none (some i)).mpr trivial)),
      fun i j lt => (clientDomain d x i j).mp (dom _ ((isEdge (some i) (some j)).mpr lt)),?_,?_,?_,?_⟩
    · intro i multi
      have ne : (data d).singleton (d.cluster i).val = false := by
        have not := mt (singleton d i).mp (not_not.mpr multi)
        exact Bool.eq_false_iff.mpr not
      have h := ep (some i) (d.cluster i).val rfl ne
      rw [insideDegree d x hx i,outsideDegree d x hx i] at h
      exact h
    · intro k
      rw [← individual d x hx k]
      exact deg k.val ((inClusters d _).mpr ⟨k,rfl⟩)
    · rw [← depotDegree d x]
      exact dep
    · intro U pos
      obtain ⟨s,rfl⟩ := allCuts U
      exact (capacity ok x hx s).mp (cuts s ((subsets d s).mpr pos))
  · rintro ⟨_,_,a,b,ep,deg,dep,cuts⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨u,v⟩ h
      have m := (isEdge u v).mp h
      cases u <;> cases v
      · contradiction
      · exact (depDomain d x _).mpr (a _)
      · contradiction
      · exact (clientDomain d x _ _).mpr (b _ _ m)
    · rintro (_|i) k e ne
      · contradiction
      have a : (d.cluster i).val = k := Option.some.inj e
      subst k
      rw [insideDegree d x hx i,outsideDegree d x hx i]
      exact ep i (by
        by_contra no
        rw [(singleton d i).mpr no] at ne
        contradiction)
    · intro k h
      obtain ⟨i,rfl⟩ := (inClusters d k).mp h
      rw [individual d x hx i]
      exact deg i
    · rw [depotDegree]
      exact dep
    · intro s h
      exact (capacity ok x hx s).mpr (cuts _ ((subsets d s).mp h))

def expand (x : Plan p) : Plan p := fun e =>
  if e ∈ edges p then x e else if e.swap ∈ edges p then x e.swap else 0

theorem retain (x : Plan p) : ∀ e ∈ edges p, expand x e = x e :=
  fun e h => if_pos h

theorem reflect (x : Plan p) : sym (expand x) ∧ ∀ i, expand x (i,i) = 0 := by
  constructor
  · rintro (_|i) (_|j)
    · rfl
    · simp [expand,isEdge]
    · simp [expand,isEdge]
    · rcases lt_trichotomy i j with lt|eq|gt
      · simp [expand,isEdge,lt,not_lt.mpr lt.le]
      · subst j; rfl
      · simp [expand,isEdge,gt,not_lt.mpr gt.le]
  · rintro (_|i) <;> simp [expand,isEdge]

theorem roundTrip (x : Plan p) (h : sym x) (z : ∀ i, x (i,i) = 0) (d : Input p) :
    expand ((WholeReference.model p).observe d x) = x := by
  funext e
  rcases e with ⟨(_|i),(_|j)⟩
  · simp [expand,isEdge,WholeReference.model,z]
  · simp [expand,isEdge,WholeReference.model]
  · simp [expand,isEdge,WholeReference.model,h none (some i)]
  · rcases lt_trichotomy i j with a|a|a
    · simp [expand,isEdge,WholeReference.model,a]
    · subst j; simp [expand,isEdge,WholeReference.model,z]
    · simp [expand,isEdge,WholeReference.model,a,not_lt.mpr a.le,h (some j) (some i)]

theorem totalCongr {α : Type} (f g : α → ℝ) (l : List α)
    (h : ∀ e ∈ l, f e = g e) : total f l = total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,total,h a (List.mem_cons_self ..),ih (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem feasibleExpand (d : Input p) (x : Plan p) (h : (WholeReference.model p).feasible d x) :
    (WholeReference.model p).feasible d (expand x) := by
  have sum (f : Edge p → Bool) :
      total (expand x) ((data d).edges.filter f) = total x ((data d).edges.filter f) :=
    totalCongr _ _ _ fun e he => retain x e (List.mem_filter.mp he).1
  rcases h with ⟨dom,atClient,atCluster,atDepot,atSet⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    rw [retain x e he]
    exact dom e he
  · intro i j a b
    rw [sum,sum]
    exact atClient i j a b
  · intro i a
    rw [sum]
    exact atCluster i a
  · rw [sum];exact atDepot
  · intro s a
    rw [sum]
    exact atSet s a

theorem sameCost (d : Input p) (x : Plan p) :
    (WholeReference.model p).value d (expand x) = (WholeReference.model p).value d x := by
  apply totalCongr
  intro e he
  rw [retain x e he]

abbrev refGraph (p : Parameter) := WholeReference.model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { submitted p with observe := fun d x => (WholeReference.model p).observe d x }

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x h
    have m := matchRows ok (expand x) (reflect x).1 (reflect x).2
    refine ⟨expand x,m.mp (feasibleExpand d x h),?_,(fee d (expand x)).symm.trans (sameCost d x)⟩
    funext e
    change (if e ∈ edges p then expand x e else 0) = (if e ∈ edges p then x e else 0)
    split
    · exact retain x e (by assumption)
    · rfl
  · intro d ok x h
    exact ⟨x,(matchRows ok x h.1 h.2.1).mpr h,rfl,fee d x⟩

private theorem optionalAll (P : Option (Fin 1) → Prop) :
    (∀ i, P i) ↔ P none ∧ P (some 0) := by
  refine ⟨fun h => ⟨h none, h (some 0)⟩, ?_⟩
  rintro h (_|i)
  · exact h.1
  · rw [show i = 0 from Subsingleton.elim _ _]
    exact h.2

-- The single-customer return trip is one undirected edge of multiplicity two.
theorem separation : ¬ ∀ p, Equivalent (WholeReference.model p) (submitted p) := by
  intro h
  let p : GParam := ⟨1,1⟩
  let d : GInput p := ⟨fun _ => 0, fun _ => 1, 1, 1, fun _ _ => 0, fun _ _ => 0⟩
  let x : (submitted p).Raw d := fun e => if e.1 = e.2 then 0 else 2
  refine candOnly (a := WholeReference.model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · refine ⟨zero_lt_one, fun _ => zero_lt_one, ?_, ?_, ?_⟩
    · intro c
      have hc : c = 0 := Subsingleton.elim _ _
      subst c
      refine ⟨⟨0,rfl⟩,?_⟩
      change (1:ℝ) + 0 ≤ 1
      norm_num
    · intro i j hne
      rfl
    · intro i j hne
      exact (hne (Subsingleton.elim _ _)).elim
  · dsimp only [submitted, x, d, p]
    all_goals norm_num [optionalAll, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    all_goals intro s hs
    all_goals
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hs
      have eq : s = {0} := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        have hv' : v = 0 := Subsingleton.elim _ _
        subst v
        simp [hi, hv]
      subst s
      exact ⟨1,by norm_num⟩
  · rintro ⟨y,hy,hp,_⟩
    have bad := congrFun hp (some (0 : Fin 1), none)
    change (0:ℝ) = 2 at bad
    norm_num at bad

end
end ClusterEdge
#print axioms ClusterEdge.orient
#print axioms ClusterEdge.ceilTest
#print axioms ClusterEdge.allCuts
#print axioms ClusterEdge.capacity
#print axioms ClusterEdge.matchRows
#print axioms ClusterEdge.retain
#print axioms ClusterEdge.roundTrip
#print axioms ClusterEdge.sameCost
#print axioms ClusterEdge.operational
#print axioms ClusterEdge.separation
