"""Specialized Lean obligations on the frozen submissions.

The helper lemmas do not assume submission correctness. Each tactic branch
must establish every obligation before the kernel can return a verdict.
"""


_P0049_HELPERS = r"""
namespace EarlyBit
open scoped BigOperators
theorem cast (b : Bool) :
    (if b then (1:ℝ) else 0) = (↑(if b then (1:ℕ) else 0) : ℝ) := by cases b <;> simp
theorem guard (q : Prop) [Decidable q] (n : ℕ) :
    (if q then (n:ℝ) else 0) = (↑(if q then n else 0) : ℝ) := by split <;> simp
theorem one (n : ℕ) : (↑n : ℝ) = 1 ↔ n = 1 := by norm_cast
theorem unit (n : ℕ) : (↑n : ℝ) ≤ 1 ↔ n ≤ 1 := by norm_cast
theorem plus (n m : ℕ) : (↑n : ℝ) ≤ (↑m : ℝ) + 1 ↔ n ≤ m+1 := by norm_cast
theorem cover (n m r : ℕ) : (↑n : ℝ) + (↑m : ℝ) - 1 ≤ (↑r : ℝ) ↔ n+m ≤ r+1 := by
  rw [sub_le_iff_le_add]
  norm_cast
end EarlyBit
"""

_P0049_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : GPlan p) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold,WholeReference.model,submitted]
      have aux : True := trivial
      ortopia_open aux [bit]
      simp only [EarlyBit.cast,EarlyBit.guard,← Nat.cast_sum, EarlyBit.one,EarlyBit.unit,
        EarlyBit.cover, Nat.cast_inj,Nat.cast_le,ge_iff_le]
      constructor
      · rintro ⟨a,b,c,e,f,g,q⟩
        exact ⟨b,c,fun t i _ => f t i,fun t q i => (a t q i).1.symm,
          fun t q i => (a t q i).2.symm,e,fun t u i => (g t u i).1,fun t u i => (g t u i).2,q⟩
      · rintro ⟨b,c,f,g,h,e,a,z,q⟩
        refine ⟨fun t u i => ⟨(g t u i).symm,(h t u i).symm⟩,b,c,e,?_,
          fun t u i => ⟨a t u i,z t u i⟩,q⟩
        intro t i
        by_cases h : t = 0
        · subst t
          rfl
        exact f t i h
    have V (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
        (gold p).value d x = (submitted p).value d x := by
      simp only [gold,WholeReference.model,submitted]
      ortopia_open hx [bit]
      simp only [Nat.cast_sum,Nat.cast_mul,EarlyBit.cast] <;> rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have q := (H d x).mp hx
      exact ⟨x,q,rfl,(V d x hx).symm⟩
    · intro d hd x hx
      have q := (H d x).mpr hx
      exact ⟨x,q,rfl,V d x q⟩
"""

_P0074_HELPERS = r"""
namespace Early74
open Audit74
open scoped BigOperators
theorem sumFin {n : ℕ} (f : Fin n → ℝ) : total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]
theorem root (v : ℝ) :
    (if h : ∃ r : ℝ, 0 ≤ r ∧ r*r = v then Classical.choose h else 0) = Real.sqrt v := by
  by_cases h : ∃ r : ℝ, 0 ≤ r ∧ r*r = v
  · rw [dif_pos h]
    obtain ⟨h1,h2⟩ := Classical.choose_spec h
    exact (Real.sqrt_mul_self h1).symm.trans (congrArg Real.sqrt h2)
  · rw [dif_neg h]
    exact (Real.sqrt_eq_zero_of_nonpos (le_of_not_ge (fun hp : 0 ≤ v =>
      h ⟨Real.sqrt v,Real.sqrt_nonneg _,Real.mul_self_sqrt hp⟩))).symm
theorem distance {n : ℕ} (a b : Vec ℝ n) :
    Audit74.sq (Real.sqrt (dist2 a b)) = dist2 a b := by
  apply Real.mul_self_sqrt
  rw [dist2,sumFin]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
theorem divmul (z t : ℝ) : (1/t)*z = z/t := by rw [one_div,mul_comm,div_eq_mul_inv]
end Early74
"""

_P0074_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : Audit74.Choice ℝ p.samples p.allocationDim) :
        (gold p).feasible d x ↔
          (submitted p).feasible d ((x.a,x.b),x.lam,x.v,x.w,x.eval,x.link) := by
      simp only [gold,WholeReference.model,submitted,Audit74.reference]
      have aux : True := trivial
      ortopia_open aux [nonnegativeRoot]
      simp only [Early74.root,Early74.distance,Early74.divmul]
      simp only [Audit74.dist2, Early74.sumFin, Audit74.sq,ge_iff_le,and_assoc]
      constructor
      · rintro ⟨a,b,c,m,u,w,r,s,t⟩
        exact ⟨a,b,c,u,w,m,r,s,t⟩
      · rintro ⟨a,b,c,u,w,m,r,s,t⟩
        exact ⟨a,b,c,m,u,w,r,s,t⟩
    have V (d : GInput p) (x : Audit74.Choice ℝ p.samples p.allocationDim) :
        (gold p).value d x =
          (submitted p).value d ((x.a,x.b),x.lam,x.v,x.w,x.eval,x.link) := by
      simp only [gold,WholeReference.model,submitted,Audit74.referenceCost,Early74.sumFin,Early74.divmul]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      exact ⟨_,(H d x).mp hx,rfl,(V d x).symm⟩
    · rintro d hd ⟨⟨a,b⟩,l,v,w,e,t⟩ hx
      exact ⟨_,(H d ⟨a,b,l,v,e,t,w⟩).mpr hx,rfl,V d ⟨a,b,l,v,e,t,w⟩⟩
"""

_P0085_HELPERS = r"""
namespace EarlyBit
open scoped BigOperators
theorem cast (b : Bool) :
    (if b then (1:ℝ) else 0) = (↑(if b then (1:ℕ) else 0) : ℝ) := by cases b <;> simp
theorem guard (q : Prop) [Decidable q] (n : ℕ) :
    (if q then (n:ℝ) else 0) = (↑(if q then n else 0) : ℝ) := by split <;> simp
theorem one (n : ℕ) : (↑n : ℝ) = 1 ↔ n = 1 := by norm_cast
theorem unit (n : ℕ) : (↑n : ℝ) ≤ 1 ↔ n ≤ 1 := by norm_cast
theorem plus (n m : ℕ) : (↑n : ℝ) ≤ (↑m : ℝ) + 1 ↔ n ≤ m+1 := by norm_cast
theorem cover (n m r : ℕ) : (↑n : ℝ) + (↑m : ℝ) - 1 ≤ (↑r : ℝ) ↔ n+m ≤ r+1 := by
  rw [sub_le_iff_le_add]
  norm_cast
end EarlyBit

namespace Early85
open scoped BigOperators
open WholeReference
theorem air (a b : ℝ) : Classical.epsilon (fun v : ℝ => 0 ≤ v ∧ v*v = a^2+b^2) =
    Real.sqrt (a*a+b*b) := by
  have hab : 0 ≤ a^2+b^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := Classical.epsilon_spec (p := fun v : ℝ => 0 ≤ v ∧ v*v = a^2+b^2)
    ⟨Real.sqrt (a^2+b^2),Real.sqrt_nonneg _,Real.mul_self_sqrt hab⟩
  rw [← pow_two, ← pow_two]
  exact (Real.sqrt_mul_self h.1).symm.trans (congrArg Real.sqrt h.2)
theorem enough {p : ℕ} (x : Plan p)
    (h0 : x.assign 0 0 = true)
    (h : ∀ i, x.truckArc i i = false ∧
      (∑ j, if x.truckArc i j then (1 : ℕ) else 0) = (if x.assign i i then 1 else 0) ∧
      (∑ j, if x.truckArc j i then (1 : ℕ) else 0) = (if x.assign i i then 1 else 0)) :
    2 ≤ ∑ j, if x.assign j j then (1 : ℕ) else 0 := by
  let A := fun j => if x.assign j j then (1 : ℕ) else 0
  let T := fun i j => if x.truckArc i j then (1 : ℕ) else 0
  have hle : (∑ j in Finset.univ.erase 0, T 0 j) ≤ ∑ j in Finset.univ.erase 0, A j := by
    apply Finset.sum_le_sum
    intro j _
    change T 0 j ≤ if x.assign j j then (1 : ℕ) else 0
    rw [← (h j).2.2]
    exact Finset.single_le_sum (f:=fun i => T i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hA : A 0 = 1 := by simp [A,h0]
  have hT : T 0 0 = 0 := by simp [T,(h 0).1]
  have he : (∑ j, T 0 j) = A 0 := (h 0).2.1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), hT, hA] at he
  change 2 ≤ ∑ j, A j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0),hA]
  omega
theorem noneOther {p : ℕ} (x : Plan p) (h0 : x.assign 0 0 = true)
    (h : (∑ j, if x.assign 0 j then (1 : ℕ) else 0) = 1)
    (j : L p) (hj : j ≠ 0) : x.assign 0 j = false := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0),if_pos h0] at h
  have hl := Finset.single_le_sum (s:=Finset.univ.erase 0)
    (f:=fun j => if x.assign 0 j then (1 : ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  cases hh : x.assign 0 j
  · rfl
  simp only [hh,if_true] at hl
  omega
theorem bool1 (b : Bool) : (if b then (1:ℕ) else 0) = 1 ↔ b = true := by cases b <;> simp
theorem bool0 (b : Bool) : (if b then (1:ℕ) else 0) = 0 ↔ b = false := by cases b <;> simp
end Early85
"""

_P0085_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold,WholeReference.model,submitted]
      have aux : True := trivial
      ortopia_open aux [bit,air]
      simp only [EarlyBit.cast,Early85.air,← Nat.cast_sum,EarlyBit.one,EarlyBit.plus,
        Nat.cast_inj,Nat.cast_le,ge_iff_le,Early85.bool1,Early85.bool0,add_assoc]
      constructor
      · rintro ⟨a,b,c,e,f,g,r,t,o,z⟩
        refine ⟨⟨g,o⟩,c,b,⟨e,Early85.enough x e t,a⟩,f,?_,fun i => (t i).1,
          fun i => ⟨(t i).2.1,(t i).2.2.symm⟩,z⟩
        intro i j
        rw [mul_comm]
        exact r i.succ j
      · rintro ⟨⟨g,o⟩,c,b,⟨e,_,a⟩,f,r,l,t,z⟩
        refine ⟨a,b,c,e,f,g,?_,fun i => ⟨l i, (t i).1,(t i).2.symm⟩,o,z⟩
        intro i j
        rw [mul_comm]
        refine Fin.cases ?_ (fun k => r k j) i
        by_cases hj : j = 0
        · subst j
          simpa using hd.2.2.1 0
        · simpa [Early85.noneOther x e (c 0) j hj] using hd.2.2.1 0
    have V (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
        (gold p).value d x = (submitted p).value d x := by
      simp only [gold,WholeReference.model,submitted]
      ortopia_open hx [bit,air,road]
      simp only [Early85.air,EarlyBit.cast,mul_comm] <;> rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have q := (H d hd x).mp hx
      exact ⟨x,q,rfl,(V d x hx).symm⟩
    · intro d hd x hx
      have q := (H d hd x).mpr hx
      exact ⟨x,q,rfl,V d x q⟩
"""

_P0122_HELPERS = r"""
namespace Early122
open WholeReference
variable {n : ℕ}
def route (d : Input n) (r : Route n) :=
  r.foldr (fun i v => (some i, (d.edge (some i) v.1).elim False (fun _ => True) ∧ v.2))
    ((none : Vertex n), True)
def cost (d : Input n) (r : Route n) :=
  r.foldr (fun i v => (some i, (d.edge (some i) v.1).elim 0 id + v.2))
    ((none : Vertex n), (0 : ℝ))
theorem edges (d : Input n) (u : Vertex n) (r : Route n) :
    followsEdges d u r ↔ ((d.edge u (route d r).1).elim False (fun _ => True) ∧ (route d r).2) := by
  induction r generalizing u with
  | nil => cases he : d.edge u none <;> simp [route, followsEdges, he]
  | cons i r ih =>
    rw [followsEdges, ih]
    change _ ∧ _ ↔ ((d.edge u (some i)).elim False (fun _ => True) ∧ _)
    cases he : d.edge u (some i) <;> simp [Option.elim, route, he]
theorem price (d : Input n) (u : Vertex n) (r : Route n) :
    routeCost d u r = (d.edge u (cost d r).1).elim 0 id + (cost d r).2 := by
  induction r generalizing u with
  | nil => cases he : d.edge u none <;> simp [cost,routeCost,he]
  | cons i r ih =>
    rw [routeCost,ih]
    change _ + _ = (d.edge u (some i)).elim 0 id + _
    cases he : d.edge u (some i) <;> simp [Option.elim, cost, he]
theorem visits (r : Route n) (i : Customer n) :
    (r.map (fun a => if a = i then (1 : ℕ) else 0)).sum = r.count i := by
  induction r with
  | nil => simp
  | cons a r ih => by_cases ha : a = i <;> simp [ha, Ne.symm, List.count_cons, ih, Nat.add_comm]
theorem totals (rs : List (Route n)) (i : Customer n) :
    (rs.map (fun r => (r.map (fun a => if a = i then (1 : ℕ) else 0)).sum)).sum =
      rs.join.count i := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.join_cons,visits,
      List.count_append] at ih ⊢
    exact congrArg (r.count i + ·) ih
theorem once (rs : List (Route n)) (h : ∀ i, rs.join.count i = 1) (r : Route n)
    (hr : r ∈ rs) : r.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro i
  rw [← h i]
  clear h
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rw [List.join_cons,List.count_append]
    rcases List.mem_cons.mp hr with h|h
    · subst a
      exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)
end Early122
"""

_P0122_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : List (List (Fin p))) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold,WholeReference.model,WholeReference.feasible,submitted,
        Early122.edges, Early122.route,Early122.totals]
      constructor
      · rintro ⟨fl,routes,once⟩
        refine ⟨fl,?_,fun r h => (routes r h).2.2.1,once,fun r h => (routes r h).2.2.2⟩
        intro r h
        exact ⟨List.length_pos.mpr (routes r h).1,
          by simpa using (routes r h).2.1.length_le_card⟩
      · rintro ⟨fl,limits,e,once,c⟩
        exact ⟨fl,fun r h => ⟨List.length_pos.mp (limits r h).1, Early122.once x once r h,
          e r h,c r h⟩,once⟩
    have V (d : GInput p) (x : List (List (Fin p))) (_ : (gold p).feasible d x) :
        (gold p).value d x = (submitted p).value d x := by
      have hf : WholeReference.routeCost d none =
          (fun r => (d.edge none (Early122.cost d r).1).elim 0 id + (Early122.cost d r).2) :=
        funext (Early122.price d none)
      simp only [gold,WholeReference.model, submitted,hf,Early122.cost] <;> rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have q := (H d x).mp hx
      exact ⟨x,q,rfl,(V d x hx).symm⟩
    · intro d hd x hx
      have q := (H d x).mpr hx
      exact ⟨x,q,rfl,V d x q⟩
"""

_P0154_HELPERS = r"""
namespace Early154
open WholeReference
abbrev p : Parameter := ⟨1,1,fun _ => 0⟩
def d : Input p where
  path := fun _ _ => 0
  duration := fun _ _ => 2
  moving := fun _ => false
  through := fun _ => true
  length := fun _ => 1
  speedLimit := fun _ => 1
  accelerationMax := 1
  brakeMax := 1
  emergencyBrake := 1
  safety := 1
  minHeadway := 1
  maxHeadway := 1
  bigM := 10
  checkPair := fun _ _ _ _ => false
def x : Plan p where
  enter := fun _ t => 2*t.val
  speed := fun _ _ => 0
  cruiseStart := fun _ _ => 1
  cruiseEnd := fun _ _ => 1
  cruiseSpeed := fun _ _ => 1
  acceleration := fun _ _ => 1
  braking := fun _ _ => -1
  leads := fun _ _ _ => false
  next := fun _ _ => true
end Early154
open Early154
"""

_P0154_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a:=gold p) (b:=submitted p) d x ?_ ?_ ?_ (h p)
    · norm_num [gold, WholeReference.model, d, p, WholeReference.Train, Fin.forall_fin_one]
    · simp only [submitted]
      refine ⟨⟨⟨2,?_⟩,?_⟩,?_⟩ <;>
        norm_num [p,d,x,Fin.forall_fin_one,Fin.sum_univ_one,Fin.val_succ]
    · rintro ⟨y,hy,ho,_⟩
      change y = x at ho
      subst y
      exact (hy.1.2.2.2.1 0 0 rfl).1 rfl
"""

_P0182_HELPERS = r"""
namespace Early182
theorem validArc (a b : Bool) :
    (¬ a = true → b = false) ↔ (b = true → a = true) := by
  cases a <;> cases b <;> simp
theorem cost (a b : Bool) (h : b = true → a = true) (w : ℝ) :
    (if a = true ∧ b = true then w else 0) = w * (if b then 1 else 0) := by
  cases b <;> simp_all
theorem used (a b : Bool) (h : b = true → a = true) :
    (if a = true ∧ b = true then (1 : ℝ) else 0) = (if b then 1 else 0) := by
  cases b <;> simp_all
end Early182
"""

_P0182_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold, WholeReference.model, WholeReference.feasible, submitted,
        Early182.validArc, Finset.card_pos, gt_iff_lt, ge_iff_le]
      constructor
      · intro hx
        have e (i j) := Early182.used _ _ (hx.1 i j)
        simp only [e]
        obtain ⟨a,r,f,q,c,b,z,t⟩ := hx
        exact ⟨⟨a, fun v _ => (b v).2.2, z⟩, fun i => (q i).1, fun i => (q i).2,
          ⟨r,f⟩,c,fun v => ⟨(b v).1,(b v).2.1⟩,
          fun i j h => by rw [mul_comm (d.allowance i j)]; exact t i j h⟩
      · intro hx
        have e (i j) := Early182.used _ _ (hx.1.1 i j)
        simp only [e] at hx
        obtain ⟨⟨a,w,z⟩,s,g,⟨r,f⟩,c,b,t⟩ := hx
        refine ⟨a,r,f,fun i => ⟨s i,g i⟩,c,?_,z,?_⟩
        · intro i
          refine ⟨(b i).1,(b i).2,?_⟩
          by_cases h : i = (Fin.last (Nat.succ p))
          · rw [h,z]
          · exact w i h
        · intro i j h
          have a := t i j h
          rw [mul_comm (d.allowance i j)] at a
          exact a
    have V (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
        (gold p).value d x = (submitted p).value d x := by
      have c (i j) := Early182.cost _ _ (h.1 i j) (d.energy i j)
      simp only [gold, WholeReference.model, submitted,c]
      rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have q := (H d x).mp hx
      exact ⟨x,q,rfl,(V d x hx).symm⟩
    · intro d hd x hx
      have q := (H d x).mpr hx
      exact ⟨x,q,rfl,V d x q⟩
"""

_P0195_HELPERS = r"""
namespace Early195
theorem reserve (b : Bool) (r m : ℕ) :
    ((if b = true then (1 : ℕ) else 0) ≤ r ∧ r ≤ m * (if b = true then 1 else 0)) ↔
    (WholeReference.bit b ≤ (r : ℝ) ∧ (r : ℝ) ≤ (m : ℝ) * WholeReference.bit b) := by
  cases b <;> simp [WholeReference.bit, Nat.one_le_cast]
  exact (show (r : ℝ) ≤ 0 ↔ r = 0 from by rw [← Nat.cast_zero (R := ℝ), Nat.cast_le, Nat.le_zero]).symm
end Early195
"""

_P0195_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold, WholeReference.model, WholeReference.feasible, submitted,
        Early195.reserve, Nat.cast_sum, Bool.not_eq_true]
      constructor
      · rintro ⟨r,g,b,c,l,f,t,o,a,u⟩
        refine ⟨fun k => ⟨r k,g k⟩,b,c,l,?_,f,fun w k s h => t w k s h.1 h.2,u⟩
        intro w k s
        split
        · rename_i hs
          exact fun h => a w k s h hs
        · rename_i hs
          exact o w k s hs
      · rintro ⟨r,b,c,l,z,f,t,u⟩
        refine ⟨fun k => (r k).1,fun k => (r k).2,b,c,l,f,
          fun w k s h q => t w k s ⟨h,q⟩,?_,?_,u⟩
        · exact fun w k s h => by simpa only [if_neg h] using z w k s
        · intro w k s h q
          have zz := z w k s
          rw [if_pos q] at zz
          exact zz h
    have V (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
        (gold p).value d x = (submitted p).value d x := by
      simp only [gold, WholeReference.model, WholeReference.profit, WholeReference.bit, submitted]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro k _
        split
        · rfl
        · rename_i hk
          have he := h.1 k
          rw [if_neg hk] at he
          simp [he.1]
      · apply Finset.sum_congr rfl
        intro k _
        by_cases hk : d.kind k = WholeReference.TrainKind.cargo
        · simp [hk]
        · simp [hk,h.2.1 k hk]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have q := (H d x).mp hx
      exact ⟨x,q,rfl,(V d x hx).symm⟩
    · intro d hd x hx
      have q := (H d x).mpr hx
      exact ⟨x,q,rfl,V d x q⟩
"""

_P0197_HELPERS = r"""
open scoped BigOperators
namespace Early197
theorem adj (b : Bool) (q : Prop) [Decidable q] :
    (if b = true ∧ q then (1 : ℝ) else 0) = if q then (if b then 1 else 0) else 0 := by
  by_cases h : q <;> simp [h]
theorem one {n : ℕ} (f : Fin n → Bool) :
    (∑ t, if f t = true then (1 : ℕ) else 0) = 1 ↔
    (∑ t, if f t = true then (1 : ℝ) else 0) = 1 := by
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_sum]
  simp only [Nat.cast_one,Nat.cast_zero,Nat.cast_ite]
end Early197
"""

_P0197_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : WholeReference.Raw p) :
        (gold p).feasible d x ↔
        (submitted p).feasible d (x.toPlan,x.pairWeight,x.singleWeight) := by
      simp only [gold, WholeReference.model, WholeReference.feasible, WholeReference.pairRows,
        WholeReference.squareRows, WholeReference.flag, WholeReference.adjacent,
        WholeReference.active, WholeReference.charge, submitted, Early197.adj,
        Early197.one, Bool.not_eq_true, ge_iff_le, mul_assoc, mul_comm, mul_left_comm]
      constructor
      · rintro ⟨lev,sym,lim,pairs,sq,sel,inact⟩
        refine ⟨lev,sym,?_,?_,?_,?_,?_,?_,?_,?_,lim⟩
        · intro i
          split
          · exact sel i ‹_›
          · exact inact i ‹_›
        · intro i j h
          have a := pairs i j h
          exact ⟨a.1,a.2.2.2.2.1⟩
        · intro i j h
          exact ⟨(pairs i j h).2.1,(pairs i j h).2.2.1⟩
        · exact fun i j h => (pairs i j h).2.2.2.1
        · intro i j h u
          have z := (pairs i j h).2.2.2.2.2
          exact ⟨z.1 u,z.2 u⟩
        · intro i h
          have a := sq i h
          exact ⟨a.2.1,fun u => ⟨a.1 u,a.2.2.2.2.2.2.2 u⟩⟩
        · intro i h
          have a := sq i h
          exact ⟨a.2.2.2.2.2.1,a.2.2.1,a.2.2.2.2.2.2.1⟩
        · intro i h
          exact ⟨(sq i h).2.2.2.1,(sq i h).2.2.2.2.1⟩
      · rintro ⟨lev,sym,choice,mass,lvl,recPair,supp,one,al,recSingle,lim⟩
        refine ⟨lev,sym,lim,?_,?_,?_,?_⟩
        · intro i j h
          exact ⟨(mass i j h).1,(lvl i j h).1,(lvl i j h).2,recPair i j h,
            (mass i j h).2,fun u => (supp i j h u).1,fun u => (supp i j h u).2⟩
        · intro i h
          exact ⟨fun t => ((one i h).2 t).1,(one i h).1,(al i h).2.1,
            (recSingle i h).1,(recSingle i h).2,(al i h).1,(al i h).2.2,
            fun t => ((one i h).2 t).2⟩
        · exact fun i h => by simpa only [if_pos h] using choice i
        · exact fun i h => by simpa only [if_neg h] using choice i
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨(x.toPlan,x.pairWeight,x.singleWeight),(H d x).mp h,rfl,rfl⟩
    · exact fun d _ x h => ⟨⟨x.1,x.2.1,x.2.2⟩,(H d ⟨x.1,x.2.1,x.2.2⟩).mpr h,rfl,rfl⟩
"""


def alternatives(pid):
    if pid == "P0049":
        return (), _P0049_HELPERS, _P0049_PROOF
    if pid == "P0074":
        return ("Mathlib.Data.Real.Sqrt", "Mathlib.Algebra.BigOperators.Fin",), _P0074_HELPERS, _P0074_PROOF
    if pid == "P0085":
        return ("Mathlib.Data.Real.Sqrt",), _P0085_HELPERS, _P0085_PROOF
    if pid == "P0122":
        return (), _P0122_HELPERS, _P0122_PROOF
    if pid == "P0154":
        return ("Mathlib.Tactic.NormNum",), _P0154_HELPERS, _P0154_PROOF
    if pid == "P0182":
        return (), _P0182_HELPERS, _P0182_PROOF
    if pid == "P0195":
        return (), _P0195_HELPERS, _P0195_PROOF
    if pid == "P0197":
        return (), _P0197_HELPERS, _P0197_PROOF
    return (), "", ""
