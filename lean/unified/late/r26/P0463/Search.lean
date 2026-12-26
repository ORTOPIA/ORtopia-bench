import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
namespace Search463

-- weighted_law, subset_values. One atom with demand vector (1,3).
-- One depot, one satellite, FE=5, SE=4, eta=1.
def load (a b : Bool) : ℕ := (if a then 1 else 0) + (if b then 3 else 0)
def candidate (k : ℕ) : Prop := ∃ a b, load a b + k = 4 ∧ load a b ≤ 4
def ceiling (mean n : ℕ) : Prop := 2*mean ≤ n*4 ∧ ∀ m : ℕ, 2*mean ≤ m*4 → n ≤ m
theorem bounds :
    5 / 4 = (1:ℕ) ∧ (∀ a b, load a b ≤ 4) ∧ candidate 0 ∧
    ceiling 1 1 ∧ ceiling 3 2 ∧ ¬ ∃ n, ceiling 1 n ∧ ceiling 3 n := by
  have h : ∀ a b, load a b ≤ 4 := by
    intro a b
    cases a <;> cases b <;> decide
  refine ⟨by decide, h, ⟨true,true,rfl, h _ _⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  · intro m hm
    omega
  · intro m hm
    omega
  · rintro ⟨n,hn,kn⟩
    have := hn.2 1 (by decide)
    have := kn.1
    omega

-- fe_routes, se_routes, all_trees, tree_identity. FE can carry just one route.
-- empty, A, B, AB, BA. Costs use the depot edge once (4) and every used SE edge once (1).
structure Plan where
  empty : ℕ
  a : ℕ
  b : ℕ
  ab : ℕ
  ba : ℕ
def valid (L : ℕ) (x : Plan) :=
  x.empty ≤ 1 ∧ x.a ≤ 1 ∧ x.b ≤ 1 ∧ x.ab ≤ 1 ∧ x.ba ≤ 1 ∧
  x.a + x.ab + x.ba = 1 ∧ x.b + x.ab + x.ba = 1 ∧
  L ≤ x.empty + x.a + x.b + x.ab + x.ba
def cost (x : Plan) := 4*x.empty + 5*x.a + 5*x.b + 7*x.ab + 7*x.ba
def optimum (L v : ℕ) := (∃ x, valid L x ∧ cost x = v) ∧ ∀ x, valid L x → v ≤ cost x
theorem sensitivity : optimum 1 7 ∧ optimum 2 10 := by
  refine ⟨⟨⟨⟨0,0,0,1,0⟩, ?_, rfl⟩, ?_⟩, ⟨⟨⟨0,1,1,0,0⟩, ?_, rfl⟩, ?_⟩⟩
  · simp [valid]
  · intro x hx
    unfold valid at hx
    unfold cost
    omega
  · simp [valid]
  · intro x hx
    unfold valid at hx
    unfold cost
    omega
#print axioms bounds
#print axioms sensitivity
end Search463

namespace TreeAudit
open scoped BigOperators
noncomputable section
open Classical
variable {C S D Ω : Type} [Fintype C]
structure Law (C : Type) where
  prob : (C → ℕ) → ℝ
  nonnegative : ∀ x, 0 ≤ prob x
  norm : HasSum prob 1
  finite : ∀ i, Summable (fun x => prob x * (x i : ℝ))
def mean (d : Law C) (i : C) := ∑' x, d.prob x * (x i : ℝ)
def variance (d : Law C) (i : C) := (∑' x, d.prob x * (x i : ℝ)^2)-(mean d i)^2
structure Weights (C Ω : Type) [Fintype Ω] where
  counts : Ω → C → ℕ
  distinct : Function.Injective counts
  mass : Ω → ℕ
  positive : ∀ o, 0 < mass o
def empirical [Fintype Ω] (d : Weights C Ω) (x : C → ℕ) : ℝ :=
  (∑ o, if d.counts o=x then (d.mass o:ℝ) else 0)/(∑ o, (d.mass o:ℝ))
def groupMean (d : Law C) (A : Finset C) := ∑ i ∈ A, mean d i
def pass (d : Law C) (cap η : ℝ) (A : Finset C) :=
  η ≤ ∑' x, if (∑ i ∈ A, (x i:ℝ)) ≤ cap then d.prob x else 0
def hit (d : Law C) (cap η : ℝ) (k : ℕ) :=
  ∃ A, pass d cap η A ∧ groupMean d A=groupMean d Finset.univ-k
def first (d : Law C) (cap η : ℝ) (k : ℕ) :=
  hit d cap η k ∧ ∀ j, hit d cap η j → k≤j
def maximum (d : Law C) (cap η : ℝ) (v : ℝ) :=
  (∃ A, pass d cap η A ∧ groupMean d A=v) ∧ ∀ A, pass d cap η A → groupMean d A≤v
theorem exactBound (d : Law C) (cap η v : ℝ) (k : ℕ)
    (opt : maximum d cap η v) (whole : groupMean d Finset.univ-v=k) :
    ∀ j, first d cap η j ↔ j=k := by
  have ok : first d cap η k := by
    obtain ⟨⟨A,h,e⟩,ub⟩ := opt
    refine ⟨⟨A,h,by linarith⟩,?_⟩
    rintro j ⟨B,hb,eb⟩
    have r : (k:ℝ)≤j := by linarith [ub B hb]
    exact_mod_cast r
  intro j
  exact ⟨fun hj => le_antisymm (hj.2 _ ok.1) (ok.2 _ hj.1),fun e => e.symm ▸ ok⟩

abbrev Vertex (D S C : Type) := D ⊕ (S ⊕ C)
def edge {V : Type} (v w : V) : Finset V := {v,w}
def chain {V : Type} (home : V) : V → List V → Finset (Finset V)
  | prev, [] => {edge prev home}
  | prev, x::xs => insert (edge prev x) (chain home x xs)
structure Tree (D S C : Type) where
  depot : D
  stops : List S
  trips : Finset (S × List C)
def served (t : Tree D S C) := t.trips.biUnion fun z => z.2.toFinset
def edges (t : Tree D S C) : Finset (Finset (Vertex D S C)) :=
  chain (.inl t.depot) (.inl t.depot) (t.stops.map (fun a => .inr (.inl a))) ∪
    t.trips.biUnion fun z => chain (.inr (.inl z.1)) (.inr (.inl z.1))
      (z.2.map (fun a => .inr (.inr a)))
def eligible (d : Law C) (cap η : ℝ) (θ : ℤ) (t : Tree D S C) :=
  t.stops ≠ [] ∧ t.stops.Nodup ∧ (t.trips.card:ℤ) ≤ θ ∧
  (∀ z ∈ t.trips, z.1 ∈ t.stops ∧ z.2≠[] ∧ z.2.Nodup ∧ pass d cap η z.2.toFinset) ∧
  ∀ i, (t.trips.filter fun z => i ∈ z.2).card ≤ 1
theorem supplyBoundary (d : Law C) (cap η : ℝ) (θ : ℤ) (t : Tree D S C) (h : eligible d cap η θ t) :
    0≤θ ∧ (θ=0 → t.trips=∅) := by
  have b := h.2.2.1
  exact ⟨by omega,fun _ => Finset.card_eq_zero.mp (by omega)⟩
def supply (q r : ℝ) := ⌊q/r⌋
def minimum (C : Type) [Fintype C] (m : C → ℝ) (c : C) (θ : ℤ) (q : ℝ) :=
  ⌈(Fintype.card C:ℝ)*m c/(θ*q)⌉
def cost (w : Finset (Vertex D S C) → ℝ) (t : Tree D S C) := ∑ e ∈ edges t, w e
def plan (x : Finset (Tree D S C)) (L : ℤ) :=
  L ≤ (x.card:ℤ) ∧ ∀ i, (x.filter fun t => i ∈ served t).card=1
def rows (T : Finset (Tree D S C)) (L : ℤ) (b : Tree D S C → Bool) :=
  L ≤ ((∑ t ∈ T, if b t then 1 else 0 : ℕ):ℤ) ∧
    ∀ i, (∑ t ∈ T, if b t then (if i∈served t then 1 else 0) else 0 : ℕ)=1
theorem binaryPlan (T : Finset (Tree D S C)) (L : ℤ) (w : Finset (Vertex D S C) → ℝ) (v : ℝ) :
    (∃ b, rows T L b ∧ (∑ t ∈ T, if b t then cost w t else 0)=v) ↔
    ∃ x ⊆ T, plan x L ∧ (∑ t ∈ x, cost w t)=v := by
  have eq (b : Tree D S C → Bool) : rows T L b ↔ plan (T.filter (fun t => b t=true)) L := by
    unfold rows plan
    simp only [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one,Nat.cast_id]
  constructor
  · rintro ⟨b,h,e⟩
    exact ⟨_,Finset.filter_subset _ _,(eq b).mp h,by rw [Finset.sum_filter]; exact e⟩
  · rintro ⟨x,hx,h,e⟩
    let b : Tree D S C → Bool := fun t => decide (t ∈ x)
    have f : T.filter (fun t => b t=true)=x := by
      ext t
      simp only [b,Finset.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨hx h,h⟩⟩
    exact ⟨b, (eq b).mpr (f.symm ▸ h), by rw [←Finset.sum_filter,f];exact e⟩
#print axioms exactBound
#print axioms supplyBoundary
#print axioms binaryPlan
end
end TreeAudit
namespace TreeAudit
open Classical
open scoped BigOperators
noncomputable section
variable {C D S Ω : Type}
def network (u v : Vertex D S C) : Prop :=
  u ≠ v ∧ match u,v with
    | .inl _,.inr (.inl _) | .inr (.inl _),.inl _ => True
    | .inr (.inl _),.inr (.inl _) => True
    | .inr (.inl _),.inr (.inr _) | .inr (.inr _),.inr (.inl _) => True
    | .inr (.inr _),.inr (.inr _) => True
    | _,_ => False
def problemData (q r η : ℝ) (w : Finset (Vertex D S C) → ℝ) :=
  q>r ∧ r≠0
theorem oneStop (u v : Vertex D S C) (h : network u v) (w : Finset (Vertex D S C) → ℝ) :
    (∑ e ∈ chain u u [v],w e)=w (edge u v) := by
  have eq : edge v u = edge u v := by
    ext t
    simp [edge,or_comm]
  simp [chain,eq]
variable [Fintype Ω]
def probBound (d : Weights C Ω) (A : Finset C) (Q : ℝ) :=
  (∑ x, if (∑ i ∈ A, (d.counts x i:ℝ)) ≤ Q then (d.mass x:ℝ) else 0) /
   (∑ x, (d.mass x:ℝ))
def avg (d : Weights C Ω) (f : (C → ℕ) → ℝ) :=
  (∑ x, (d.mass x:ℝ)*f (d.counts x))/(∑ x, (d.mass x:ℝ))
def var (d : Weights C Ω) (i : C) :=
  avg d (fun a => (a i:ℝ)^2) - (avg d (fun a => a i))^2
theorem weightedPass (d : Weights C Ω) (A : Finset C) (Q : ℝ) :
    probBound d A Q=avg d (fun a => if (∑ i ∈ A, (a i : ℝ))≤Q then 1 else 0) := by
  simp [avg,probBound,mul_ite]
theorem demandMass [Fintype C] (d : Weights C Ω) (o : Ω) :
    empirical d (d.counts o)=(d.mass o:ℝ)/(∑ x, (d.mass x:ℝ)) := by
  simp [empirical,d.distinct.eq_iff]
#print axioms oneStop
#print axioms weightedPass
#print axioms demandMass
end
end TreeAudit
namespace TreeAudit
noncomputable section
variable {D S C : Type} [Fintype C]
-- Partial operators keep the mathematical undefined cases explicit even
-- though real division is total in Lean.
def vehicles (fe se : ℝ) : Option ℤ :=
  if se=0 then none else some (supply fe se)
def lowerBound (n : ℕ) (avg cap : ℝ) (θ : ℤ) : Option ℤ :=
  if (θ:ℝ)*cap=0 then none else some ⌈(n:ℝ)*avg/((θ:ℝ)*cap)⌉
theorem boundary (d : Law C) (fe se η : ℝ) (θ : ℤ) (cap m : ℝ) :
    (vehicles fe se=none ↔ se=0) ∧
    (θ<0 → ¬∃ t : Tree D S C, eligible d se η θ t) ∧
    (θ=0 → ∀ t : Tree D S C, eligible d se η θ t → t.trips=∅) ∧
    (lowerBound (Fintype.card C) m cap θ=none ↔ θ=0 ∨ cap=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · by_cases zero : se=0 <;> simp [vehicles,zero]
  · rintro neg ⟨t,h⟩
    exact (not_lt.mpr (supplyBoundary d se η θ t h).1) neg
  · intro zero t h
    exact (supplyBoundary d se η θ t h).2 zero
  · by_cases zero : θ=0
    · simp [zero,lowerBound]
    · have neq : (θ:ℝ)≠0 := by exact_mod_cast zero
      by_cases c : cap=0
      · simp [c,lowerBound]
      · simp [lowerBound,mul_ne_zero neq c,zero,c]
theorem customerIndex (m : C → ℝ) (i j : C) (fe se cap : ℝ)
    (hse : se≠0) (hθ : supply fe se≠0) (hC : cap≠0) (eq : m i=m j) :
    vehicles fe se=some (supply fe se) ∧
    lowerBound (Fintype.card C) (m i) cap (supply fe se)=some (minimum C m j (supply fe se) cap) := by
  have ne : (supply fe se:ℝ)≠0 := by exact_mod_cast hθ
  simp [vehicles,hse,lowerBound,mul_ne_zero ne hC,minimum,eq]
#print axioms boundary
#print axioms customerIndex
end
end TreeAudit

namespace TreeAudit
noncomputable section
open Classical
variable {A C S D : Type} [Fintype C] [Fintype S] [Fintype D]
def words (A : Type) [Fintype A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun a : A => (words A n).image (List.cons a))
theorem wordComplete [Fintype A] (s : List A) (n : ℕ) (h : s.length ≤ n) :
    s ∈ words A n := by
  induction n generalizing s with
  | zero => cases s <;> simp_all [words]
  | succ n ih =>
    cases s with
    | nil => simp [words]
    | cons a s =>
      rw [words]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
       ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨s,ih s (by simpa using h),rfl⟩⟩)
theorem nodupWord [Fintype A] (s : List A) (h : s.Nodup) :
    s ∈ words A (Fintype.card A) := by
  apply wordComplete
  rw [← List.toFinset_card_of_nodup h]
  exact Finset.card_le_univ _
def allTrips (S C : Type) [Fintype S] [Fintype C] :=
  Finset.univ.biUnion fun s : S => (words C (Fintype.card C)).image (Prod.mk s)
def catalogue (D S : Type) [Fintype S] [Fintype D] (d : Law C) (q η : ℝ) (θ : ℤ) :=
  (Finset.univ.biUnion fun j : D =>
    (words S (Fintype.card S)).biUnion fun l =>
      (allTrips S C).powerset.image (Tree.mk j l)).filter (eligible d q η θ)
theorem catalogueExact (d : Law C) (q η : ℝ) (θ : ℤ) (t : Tree D S C) :
    t ∈ catalogue D S d q η θ ↔ eligible d q η θ t := by
  unfold catalogue
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  refine Finset.mem_biUnion.mpr ⟨t.depot,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨t.stops,nodupWord _ h.2.1,Finset.mem_image.mpr
    ⟨t.trips,Finset.mem_powerset.mpr ?_,rfl⟩⟩⟩
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨z.1,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨z.2,nodupWord _ (h.2.2.2.1 z hz).2.2.1,rfl⟩⟩
theorem completeMaster (d : Law C) (q η : ℝ) (θ : ℤ) (c : C) (v objective : ℝ)
    (w : Finset (Vertex D S C) → ℝ)
    (opt : maximum d q η v) (whole : ∃ n : ℕ, groupMean d Finset.univ-v=n) :
    (∃ k, first d q η k ∧ ∃ b, rows (catalogue D S d q η θ)
       (minimum C (mean d) c θ (groupMean d Finset.univ-k)) b ∧
       (∑ t ∈ catalogue D S d q η θ, if b t then cost w t else 0)=objective) ↔
    ∃ x : Finset (Tree D S C), (∀ t ∈ x, eligible d q η θ t) ∧
      plan x (minimum C (mean d) c θ v) ∧ (∑ t ∈ x, cost w t)=objective := by
  obtain ⟨n,h⟩ := whole
  have eq : groupMean d Finset.univ-(n:ℝ)=v := by linarith
  simp only [exactBound d q η v n opt h,exists_eq_left,eq,binaryPlan]
  have sub (x : Finset (Tree D S C)) :
      x ⊆ catalogue D S d q η θ ↔ ∀ t ∈ x, eligible d q η θ t :=
    ⟨fun hs t ht => (catalogueExact _ _ _ _ _).mp (hs ht),
     fun hs t ht => (catalogueExact _ _ _ _ _).mpr (hs t ht)⟩
  simp only [sub]
#print axioms catalogueExact
#print axioms completeMaster
end
end TreeAudit


namespace TreeAudit
noncomputable section
open Classical
variable {C D S Ω : Type} [Fintype C] [Fintype D] [Fintype S]
-- The two printed preprocessing requirements, including impossible cases.
def boundedSearch (d : Law C) (q η v : ℝ) :=
  ∃ k, first d q η k ∧ v = groupMean d Finset.univ-k ∧
      ∀ A, v < groupMean d A → ¬ pass d q η A
theorem exactSearch (d : Law C) (q η v : ℝ) :
    boundedSearch d q η v ↔ maximum d q η v ∧ ∃ n : ℕ, groupMean d Finset.univ-v=n := by
  constructor
  · rintro ⟨k,⟨⟨A,h,e⟩,_⟩,rfl,hb⟩
    exact ⟨⟨⟨A,h,e⟩,fun B hp => le_of_not_gt (fun lt => hb B lt hp)⟩,k,by linarith⟩
  · rintro ⟨mx,k,h⟩
    exact ⟨k,(exactBound d q η v k mx h k).mpr rfl,by linarith,
      fun A lt hp => (mx.2 A hp).not_lt lt⟩
theorem empiricalAverage [Fintype Ω] (d : Weights C Ω) (f : (C → ℕ) → ℝ) :
    (∑' x, empirical d x * f x) = avg d f := by
  rw [tsum_eq_sum (s:=Finset.univ.image d.counts)]
  · rw [Finset.sum_image (fun _ _ _ _ h => d.distinct h)]
    unfold avg
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro o _
    rw [demandMass, div_mul_eq_mul_div]
  · intro x hx
    have h : ∀ o, d.counts o ≠ x :=
      fun o e => hx (Finset.mem_image.mpr ⟨o,Finset.mem_univ _,e⟩)
    simp [empirical,h]
theorem dataMoments [Fintype Ω] (d : Weights C Ω) (i : C)
    (p : Law C) (h : p.prob = empirical d) :
    mean p i = avg d (fun x => x i) ∧ variance p i = var d i := by
  unfold variance mean var
  rw [h,empiricalAverage d (fun x => (x i:ℝ)),empiricalAverage d (fun x => (x i:ℝ)^2)]
  exact ⟨rfl,rfl⟩
-- The unresolved subscript c is not chosen by the optimiser. This statement
-- is uniform in its supplied mean, even when no preprocessing answer exists.
theorem everyMaster (d : Law C) (fe q η v mc objective : ℝ)
    (w : Finset (Vertex D S C) → ℝ) :
    (problemData fe q η w ∧ boundedSearch d q η v ∧
       ∃ L, lowerBound (Fintype.card C) mc v (supply fe q) = some L ∧
         ∃ b, rows (catalogue D S d q η (supply fe q)) L b ∧
         (∑ t ∈ catalogue D S d q η (supply fe q), if b t then cost w t else 0)=objective) ↔
    (fe>q ∧ q≠0) ∧ (maximum d q η v ∧ ∃ n : ℕ, groupMean d Finset.univ-v=n) ∧
    (supply fe q:ℝ)*v≠0 ∧ ∃ x : Finset (Tree D S C),
       (∀ t ∈ x, eligible d q η (supply fe q) t) ∧
       plan x ⌈(Fintype.card C:ℝ)*mc/((supply fe q:ℝ)*v)⌉ ∧
       (∑ t ∈ x, cost w t)=objective := by
  have sub (x : Finset (Tree D S C)) :
      x ⊆ catalogue D S d q η (supply fe q) ↔ ∀ t ∈ x, eligible d q η (supply fe q) t :=
    ⟨fun h t ht => (catalogueExact _ _ _ _ _).mp (h ht),
      fun h t ht => (catalogueExact _ _ _ _ _).mpr (h t ht)⟩
  by_cases z : (supply fe q:ℝ)*v=0
  · simp [lowerBound,z]
  · simp only [problemData,exactSearch,lowerBound,z,if_false,Option.some.injEq,
      exists_eq_left',binaryPlan,sub,ne_eq,not_false_eq_true,true_and]
#print axioms exactSearch
#print axioms empiricalAverage
#print axioms dataMoments
#print axioms everyMaster
end
end TreeAudit
