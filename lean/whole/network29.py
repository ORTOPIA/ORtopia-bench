"""Lean probes for network and scheduling models.

Each attempt supplies a proof over the parsed submission. The search may
fail on a different submission and must then yield to generic strategies.
"""

_P0015_HELPERS = r"""
open scoped BigOperators
namespace OrtopiaItinerary
open WholeReference
def allowed {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
    (∀ s i r, (x.direct s i r = true → d.relevant s i = true ∧ d.belongs s i r = true) ∧
      (x.inserted s i r = true → d.relevant s i = true ∧ d.insertable s i r = true) ∧
      (x.removed s i r = true → d.relevant s i = true ∧ d.belongs s i r = true ∧
       (∃ j, d.relevant s j = true ∧ d.insertable s j r = true) ∧ ¬ d.nonscheduled s r = true)) ∧
    (∀ s r t, x.linked s r t = true → d.arc s r t = true)
theorem bnotEq (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
theorem zeroGuard (P : Prop) (b : Bool) :
    (¬ P → (if b = true then 1 else 0 : ℕ) = 0) ↔ (b = true → P) := by
  cases b <;> simp
theorem guardSwap (a b c d : Prop) :
    ((a ∧ (b ∧ c)) ∧ d) ↔ b ∧ c ∧ a ∧ d := by
  exact ⟨fun h => ⟨h.1.2.1,h.1.2.2,h.1.1,h.2⟩, fun h => ⟨⟨h.2.2.1,h.1,h.2.1⟩,h.2.2.2⟩⟩
theorem asEq (m n : ℕ) : m = n ↔ (m : ℝ) = (n : ℝ) := Nat.cast_inj.symm
theorem asLe (m n : ℕ) : m ≤ n ↔ (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.symm
theorem mask (P : Prop) [Decidable P] (b : Bool) (h : b = true → P) :
    (if P then (if b = true then 1 else 0 : ℝ) else 0) =
    (if b = true then 1 else 0 : ℝ) := by
  cases b <;> simp_all
theorem outMask (P Q : Prop) [Decidable P] [Decidable Q] (b : Bool) (h : b = true → Q) :
    (if P ∧ Q then (if b = true then 1 else 0 : ℝ) else 0) =
    (if P then (if b = true then 1 else 0 : ℝ) else 0) := by
  cases b <;> simp_all
theorem useMask (P : Prop) [Decidable P] (n b : Bool) (h : b = true → P) :
    (if P ∧ ¬ n = true then (if b = true then 1 else 0 : ℝ) else 0) =
    (if n = true then 0 else (if b = true then 1 else 0 : ℝ)) := by
  cases n <;> cases b <;> simp_all

theorem costMask (P : Prop) [Decidable P] (b : Bool) (h : b = true → P) (z : ℝ) :
    (if P then z * (if b = true then 1 else 0 : ℝ) else 0) =
    z * (if b = true then 1 else 0 : ℝ) := by
  cases b <;> simp_all
theorem adjMask (P : Prop) [Decidable P] (n b : Bool) (h : b = true → P) (z : ℝ) :
    (if P ∧ ¬ n = true then z * (if b = true then 1 else 0 : ℝ) else 0) =
    (if n = true then 0 else z * (if b = true then 1 else 0 : ℝ)) := by
  cases n <;> cases b <;> simp_all
end OrtopiaItinerary
open OrtopiaItinerary
"""

_P0015_BRANCH = r"""  | ortopia_try 2000000 =>
    apply Pilot.Finding.equivalent
    intro p
    have L (d : GInput p) (x : GPlan p) : (gold p).feasible d x → allowed d x := by
      intro hx
      simp only [gold, WholeReference.model] at hx
      ortopia_open hx [canUse, canInsert, canRemove, anyUse, anyInsert, bit]
      simp only [Bool.and_eq_true, bnotEq, decide_eq_true_eq, guardSwap] at hx
      exact ⟨hx.1,hx.2.1⟩
    have R (d : GInput p) (x : GPlan p) : (submitted p).feasible d x → allowed d x := by
      intro hx
      simp only [submitted, zeroGuard] at hx
      exact hx.1
    have H (d : GInput p) (x : GPlan p) (ha : allowed d x) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have hx : True := trivial
      simp only [gold, WholeReference.model, submitted, zeroGuard]
      ortopia_open hx [canUse, canInsert, canRemove, anyUse, anyInsert, bit]
      simp only [Bool.and_eq_true, bnotEq, decide_eq_true_eq,
        asEq, asLe, Nat.cast_ite, Nat.cast_sum, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      have md (s i r) := mask _ _ (ha.1 s i r).1
      have mi (s i r) := mask _ _ (ha.1 s i r).2.1
      have mr (s i r) := mask _ _ (ha.1 s i r).2.2
      have ml (s r t) (P : Prop) [Decidable P] := outMask P _ _ (ha.2 s r t)
      have cd (s i r) := useMask (d.belongs s i r = true) (d.nonscheduled s r)
        (x.direct s i r) (fun h => ((ha.1 s i r).1 h).2)
      have ci (s i r) := mask (d.insertable s i r = true) (x.inserted s i r)
        (fun h => ((ha.1 s i r).2.1 h).2)
      have cr (s i r) := mask _ (x.removed s i r) (fun h => ((ha.1 s i r).2.2 h).2)
      simp only [md, mi, mr, ml, cd, ci, cr, Finset.sum_add_distrib]
      constructor
      · rintro ⟨_,_,lim,ass,ns,bal,io,cap⟩
        refine ⟨ha,lim,ass,ns,?_,fun s r h => (io s r h).1, fun s r h => (io s r h).2,cap⟩
        exact fun s r h => bal s r h.1 (by simpa using h.2)
      · rintro ⟨_,lim,ass,ns,bal,outg,inc,cap⟩
        refine ⟨?_,ha.2,lim,ass,ns,?_,fun s r h => ⟨outg s r h,inc s r h⟩,cap⟩
        · intro s i r
          have hh := ha.1 s i r
          refine ⟨hh.1,hh.2.1,?_⟩
          intro h
          have hm := hh.2.2 h
          exact ⟨⟨hm.2.2.1,hm.1,hm.2.1⟩, by simpa using hm.2.2.2⟩
        · exact fun s r h hn => bal s r ⟨h,by simp [hn]⟩
    have V (d : GInput p) (x : GPlan p) (ha : allowed d x) :
        (gold p).value d x = (submitted p).value d x := by
      have hx : True := trivial
      simp only [gold, WholeReference.model, submitted, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      ortopia_open hx [bit]
      have md (s i r) := costMask (d.belongs s i r = true) (x.direct s i r)
        (fun h => ((ha.1 s i r).1 h).2)
      have ma (s i r) := adjMask (d.belongs s i r = true) (d.nonscheduled s r)
        (x.direct s i r) (fun h => ((ha.1 s i r).1 h).2)
      have mi (s i r) := costMask (d.insertable s i r = true) (x.inserted s i r)
        (fun h => ((ha.1 s i r).2.1 h).2)
      have mr (s i r) := costMask _ (x.removed s i r) (fun h => ((ha.1 s i r).2.2 h).2)
      have ml (s r t) := costMask _ _ (ha.2 s r t)
      simp only [ma, md, mi, mr, ml]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      by_cases hr : d.relevant s i = true
      · rw [if_pos hr]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      · have hn := hr
        have nd (r) : ¬ x.direct s i r = true := fun h => hn ((ha.1 s i r).1 h).1
        have ni (r) : ¬ x.inserted s i r = true := fun h => hn ((ha.1 s i r).2.1 h).1
        have nr (r) : ¬ x.removed s i r = true := fun h => hn ((ha.1 s i r).2.2 h).1
        simp [nd, ni, nr, hr]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(H d x (L d x h)).mp h,rfl,(V d x (L d x h)).symm⟩
    · exact fun d _ x h => ⟨x,(H d x (R d x h)).mpr h,rfl,V d x (R d x h)⟩
"""

_P0023_HELPERS = r"""
namespace OrtopiaUnusedThreshold
open WholeReference
abbrev size : Parameter := 1
def input : Input size := ⟨1, 0, 1, fun _ => 0, 0, fun _ => 1, fun _ => 0⟩
def plan : Plan size := {
  upper := 0
  assigned := fun _ _ => true
  appointment := fun _ => 0
  complete := fun _ b => if b.val = 0 then 0 else 1
  gap := fun _ _ => 0
  overtime := fun _ => 1
  branch := fun _ _ => false
  attends := fun _ _ _ => true
  compare := fun _ _ _ => false
  breakpoint := fun _ _ b => decide (b.val = 1)
  patientBreak := fun _ _ b => decide (b.val = 1)
  threshold := fun _ _ => 0
  remainder := fun _ _ _ => 0 }
theorem legal : (gold size).accepts input := by
  simp [gold, WholeReference.model, input, size]
theorem violation : ¬ (gold size).feasible input plan := by
  intro hx
  have h := (hx.2.2.2.2.2.2.2.2.2.2.2.2.1 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)).1
  change (∑ _ : Fin 1, (1 : ℝ) * 1) ≤ 0 + 0 at h
  simp at h
  exact not_le_of_gt (zero_lt_one : (0 : ℝ) < 1) h
end OrtopiaUnusedThreshold
open OrtopiaUnusedThreshold
"""

_P0023_BRANCH = r"""  | ortopia_try 950000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold size) (b := submitted size)
      input plan legal ?_ ?_ (h size)
    · simp [submitted, plan, input, size, Fin.sum_univ_one, Fin.sum_univ_succ, Fin.eq_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        split <;> simp
      · intro i h0
        simp [h0]
      · decide
    · rintro ⟨x, hx, heq, _⟩
      change x = plan at heq
      subst x
      exact violation hx
"""

_P0028_HELPERS = r"""
namespace OrtopiaPathCost
open WholeReference
open scoped BigOperators
abbrev size : Parameter := ⟨1,1,2,fun _ => 1,fun _ => 1,fun _ => false⟩
def input : Input size := {
  tail := fun _ => (0 : Fin 2)
  head := fun _ => (1 : Fin 2)
  origin := fun _ => (0 : Fin 2)
  destination := fun _ => (1 : Fin 2)
  path := fun _ _ => [(0 : Fin 1)]
  truck := fun _ => true
  freq := fun _ _ => 1
  perTrip := fun _ => 1
  fixedCost := fun _ => 0
  demand := fun _ => 1
  timeValue := fun _ => -1
  reliabilityValue := fun _ => 0
  travel := fun _ _ => 1
  unreliable := fun _ _ => 0
  variableCost := fun _ _ => 0
  deadline := fun _ => 1
  outside := fun _ => 1
  rival := fun _ => 0
  waitCost := 0
  idlePenalty := 0 }
def plan : Plan size := {
  chooseFreq := fun _ _ => true
  selected := fun _ _ => true
  outsideChosen := fun _ => false
  rivalChosen := fun _ => false
  volume := fun _ _ => 1
  outsideVolume := fun _ => 0
  rivalVolume := fun _ => 0
  price := fun _ _ => 1
  marginalCost := fun _ => 0
  assigned := fun _ _ _ _ => 0 }
theorem legal : (gold size).accepts input := by
  constructor
  · intro a
    exact ⟨Nat.zero_lt_succ 0, fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm,
      fun _ => Nat.zero_lt_succ 0⟩
  · intro k
    refine ⟨fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm, ?_,
      zero_lt_one, zero_lt_one, by simp [size]⟩
    intro xs
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨rfl,rfl⟩, by change [(0 : Fin 2),1].Nodup; decide⟩
    · intro hs
      cases xs with
      | nil =>
        have he : (0 : Fin 2) = 1 := hs.1
        exact False.elim ((by decide : (0 : Fin 2) ≠ 1) he)
      | cons a as =>
        cases as with
        | nil => exact ⟨(0 : Fin 1), congrArg (fun z => [z]) (Fin.eq_zero a).symm⟩
        | cons b rest =>
          have he : (0 : Fin 2) = 1 := hs.1.2.1
          exact False.elim ((by decide : (0 : Fin 2) ≠ 1) he)
theorem feasible : (gold size).feasible input plan := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    change (∑ _ : Fin 1, (1 : ℝ)) = 1 ∧
      (∑ _ : Fin 1, ∑ _ : Fin 1, if a ∈ [(0 : Fin 1)] then (1 : ℝ) else 0) ≤
      (1 : ℝ) * ∑ _ : Fin 1, (↑(1 : ℕ) : ℝ) * 1
    simp [Fin.eq_zero a]
  · intro k
    change (∑ _ : Fin 1, (1 : ℝ)) + 0 + 0 = 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 * 0 ∧
      (1 : ℝ) - 0 ≤ 1 * (1 - 0) ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧
      (false = true → _) ∧ (false = false → false = false ∧ (0 : ℝ) = 0)
    simp
  · intro k l
    simp only [input, plan, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 * 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 1 + (-1 * (1 + (∑ _ : Fin 1, (0 : ℝ) * 1)) + 0 * 0) - 0 ∧
      (1 : ℝ) + (-1 * (1 + (∑ _ : Fin 1, (0 : ℝ) * 1)) + 0 * 0) - 0 ≤
        _ * (1 - 1) ∧ (1 : ℝ) + (∑ _ : Fin 1, (0 : ℝ) * 1) ≤ 1 + _ * (1 - 1)
    simp
  · intro k l a i
    simp [input, plan]
end OrtopiaPathCost
open OrtopiaPathCost
"""

_P0028_BRANCH = r"""  | ortopia_try 800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold size) (b := submitted size)
      input plan legal feasible ?_ (h size)
    rintro ⟨x, hx, _, _⟩
    have hc := (hx.2.2.1 (0 : Fin 1) (0 : Fin 1)).2
    simp [input, size] at hc
    exact not_le_of_gt (zero_lt_one : (0 : ℝ) < 1) hc
"""

_P0030_HELPERS = r"""
open scoped BigOperators
namespace OrtopiaRouting
open WholeReference

theorem prev {n : ℕ} (t : Fin n) (g : Fin n → ℝ) (z : ℝ) :
    (if t.val = 0 then z else ∑ s : Fin n, if s.val + 1 = t.val then g s else 0) =
    (if t.val = 0 then z else g ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩) := by
  split
  · rfl
  · rename_i h
    let a : Fin n := ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩
    have ha : a.val + 1 = t.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
    have iff (s : Fin n) : s.val + 1 = t.val ↔ s = a :=
      ⟨fun he => Fin.ext (Nat.add_right_cancel (he.trans ha.symm)), by rintro rfl; exact ha⟩
    simp_rw [iff]
    simp [a]

theorem remainder {p : Parameter} (d : Input p) (t : T p) (s : S p) :
    (∑ u : T p, if u.val ≥ t.val then ∑ i, d.demand i u s else 0) =
    ∑ i : I p, ∑ u : T p, if t ≤ u then d.demand i u s else 0 := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : I p) (u : T p) => if t ≤ u then d.demand i u s else 0)]
  apply Finset.sum_congr rfl
  intro u _
  change (if t ≤ u then _ else _) = _
  by_cases h : t ≤ u <;> simp [h]

theorem shipments {p : Parameter} (x : Plan p) (t : T p) (s : S p) :
    (∑ k, ∑ i, x.delivered i k t s) = ∑ i, ∑ k, x.delivered i k t s := Finset.sum_comm

theorem prefixRoute {n : ℕ} (f : Fin (n+1) → Bool) (j : Fin n) :
    (∑ i : Fin (n+1), if i ≠ 0 ∧ i ≤ j.succ then
      (2 : ℝ) ^ (j.succ.val - i.val) * (if f i = true then 1 else 0) else 0) =
    ∑ i : Fin n, if i ≤ j then (2 : ℝ) ^ (j.val - i.val) *
      (if f i.succ = true then 1 else 0) else 0 := by
  rw [Fin.sum_univ_succ]
  have hn (i : Fin n) : ¬ i.succ = 0 := Fin.succ_ne_zero i
  simp [hn, Fin.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem groupSum {n : ℕ} (g : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, if i ∈ g then f i else 0) = ∑ i ∈ g, f i := by
  rw [← Finset.sum_filter]
  simp

theorem leSum {α : Type} [Fintype α] (f : α → ℕ) (n : ℕ) :
    (∑ i, f i) ≤ n ↔ (∑ i, (f i : ℝ)) ≤ (n : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_le]
theorem eqSum {α : Type} [Fintype α] (f : α → ℕ) (n : ℕ) :
    (∑ i, f i) = n ↔ (∑ i, (f i : ℝ)) = (n : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_inj]
theorem addLe (x y z : ℕ) : x + y ≤ z ↔ (x : ℝ) + (y : ℝ) ≤ (z : ℝ) := by
  rw [← Nat.cast_add, Nat.cast_le]
theorem leBit (m : ℕ) (b : Bool) :
    m ≤ (if b = true then 1 else 0 : ℕ) ↔
      (m : ℝ) ≤ (if b = true then 1 else 0 : ℝ) := by
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end OrtopiaRouting
open OrtopiaRouting
"""

_P0030_BRANCH = r"""  | ortopia_try 2200000 =>
    apply Pilot.Finding.equivalent
    intro p
    have H (d : GInput p) (x : GPlan p) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have hx : True := trivial
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hx [bit, remaining, previous, prefixWeight]
      simp only [prev, remainder, shipments, ge_iff_le, leSum, eqSum, addLe, leBit,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, prefixRoute, groupSum]
      constructor
      · rintro ⟨plant,cust,nonneg,veh,bound,once,degree,cuts,depot,edge,ord⟩
        refine ⟨⟨fun t s => (plant t s).2.2.1, nonneg, fun i k t s => (bound i k t s).1,
          fun i t s => (cust i t s).2.2⟩, fun e k t => (edge e k t).1,
          fun t s => (plant t s).1, fun i t s => (cust i t s).1,
          fun t s => (plant t s).2.1, fun i t s => (cust i t s).2.1,
          fun t s => (plant t s).2.2.2, veh, fun i k t s => (bound i k t s).2,
          once, degree, ?_, depot, fun e k t => (edge e k t).2, ?_, ?_⟩
        · rintro g i k t ⟨hz,hc,hi⟩
          exact le_sub_iff_add_le.mp (cuts g i.succ k t hz hc hi)
        · exact fun k l t h => (ord k l h t).1
        · exact fun i k l t h => (ord k l h t).2 i
      · rintro ⟨⟨prod,inv,del,short⟩,passes,plant,cust,plantLim,custLim,act,veh,bound,
          once,degree,cuts,depot,edge,ord,pre⟩
        refine ⟨fun t s => ⟨plant t s, plantLim t s, prod t s, act t s⟩,
          fun i t s => ⟨cust i t s, custLim i t s, short i t s⟩,
          inv, veh, fun i k t s => ⟨del i k t s,bound i k t s⟩,
          once,degree,?_,depot, fun e k t => ⟨passes e k t,edge e k t⟩, ?_⟩
        · intro g j k t hz hc hj
          refine Fin.cases ?_ (fun i => ?_) j hj
          · exact fun h => False.elim (hz h)
          · exact fun h => le_sub_iff_add_le.mpr (cuts g i k t ⟨hz,hc,h⟩)
        · exact fun k l h t => ⟨ord k l t h, fun i => pre i k l t h⟩
    have V (d : GInput p) (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
      have hx : True := trivial
      simp only [gold, WholeReference.model, submitted, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      ortopia_open hx [bit]
      congr 1
      · apply Finset.sum_congr rfl
        intro t _
        exact congrArg (fun w => _ + w) Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(H d x).mp h,rfl,(V d x).symm⟩
    · exact fun d _ x h => ⟨x,(H d x).mpr h,rfl,V d x⟩
"""

_P0034_HELPERS = r"""
namespace OrtopiaInertDual
open WholeReference
abbrev size : Parameter := ⟨1,1,1,1,1⟩
def input : Input size := {
  roundTrip := fun _ _ _ => (0 : Fin 1)
  distance := fun _ _ => 0
  tolerance := 0
  candidate := fun _ _ => true
  needs := fun _ _ _ => false
  applicable := fun _ _ => true
  tripOrigin := fun _ => (0 : Fin 1)
  length := fun _ => 0
  fallback := fun _ => 0
  volume := fun _ => 1
  unmetWeight := fun _ => 0
  siteCoeff := fun _ _ => 0
  requiredService := 0
  siteLimit := fun _ => 1
  mean := fun _ _ => 0
  threshold := fun _ => 0
  covariance := fun _ _ _ => 0
  covarianceRoot := fun _ _ _ => 0
  sender := fun _ => (0 : Fin 1)
  receiver := fun _ => (0 : Fin 1)
  susceptance := fun _ => 1
  renewableLimit := fun _ => 1
  timeScale := 1
  conversion := 1
  operatingFactor := 1
  bigM := 1
  siteCost := fun _ => 0
  powerCost := fun _ => 0
  lineCost := fun _ => 0
  renewableCost := fun _ => 0
  importCost := fun _ => 0
  transportCost := fun _ _ => 0 }
def plan : Plan size := {
  opened := fun _ => false
  cover := fun _ _ => false
  reaches := fun _ => false
  jointOpen := fun _ => false
  pair := fun _ _ _ => false
  triple := fun _ _ _ => false
  fraction := fun _ => 0
  capacity := fun _ => 0
  demand := fun _ => 0
  alpha := fun _ => 0
  beta := fun _ => 0
  chosen := fun _ _ => true
  fallback := fun _ => false
  served := fun _ _ => 0
  project := fun _ => 0
  renewable := fun _ => 0
  imported := fun _ => 0
  consumed := fun _ => 0
  angle := fun _ => 0
  flow := fun _ => 0
  lineCapacity := fun _ => 0
  shipped := fun _ _ => 0
  routeValue := fun _ => 0
  dual := fun _ _ => 1
  activeDual := fun _ _ => 0 }
theorem legal : (gold size).accepts input := by
  simp [gold, WholeReference.model, input]
theorem violation : ¬ (gold size).feasible input plan := by
  intro hx
  have h := hx.2.2.2.2.2.2.2.2.2.2 (0 : Fin 1) (0 : Fin 1) (by simp [input])
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h.1
end OrtopiaInertDual
open OrtopiaInertDual
"""

_P0034_BRANCH = r"""  | ortopia_try 950000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold size) (b := submitted size)
      input plan legal ?_ ?_ (h size)
    · simp [submitted, plan, input, size, Fin.sum_univ_one]
    · rintro ⟨x, hx, heq, _⟩
      change x = plan at heq
      subst x
      exact violation hx
"""

_P0047_HELPERS = r"""
namespace OrtopiaInactiveArc
open WholeReference
abbrev size : Parameter := ⟨1,1⟩
abbrev node := N size
abbrev start1 : node := .inl 0
abbrev end1 : node := .inl 1
abbrev start2 : node := .inl 2
abbrev end2 : node := .inl 3
abbrev a : node := .inr ((0 : Fin 1),false)
abbrev b : node := .inr ((0 : Fin 1),true)
def arc (i j : node) : Bool := decide (
  (i = start1 ∧ j = a) ∨ (i = a ∧ j = end1) ∨
  (i = start2 ∧ j = b) ∨ (i = b ∧ j = end2))
def input : Input size := ⟨arc, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
  fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, 0, 0, 1⟩
def plan : Plan size := {
  takes := fun _ _ _ => true
  unload := fun _ _ => false
  reload := fun _ _ => false
  anyUnload := fun _ => false
  anyReload := fun _ => false
  actual := fun _ _ => 0
  perceived := fun _ _ => 0
  load := fun _ _ => 0
  doneUnloading := fun _ => 0
  ready := fun _ => 0
  available := fun _ => 0
  ride := fun _ => 0
  unifiedActual := fun _ => 0
  unifiedPerceived := fun _ => 0
  loadSlack := fun _ _ _ => 0
  timeSlack := fun _ _ _ => 0
  actualLink := fun _ _ _ => 0
  perceivedLink := fun _ _ _ => 0
  excess := fun _ _ => 0
  side := fun _ _ => false
  factor := fun _ _ => 1 }
def rank (i : node) (_ : K size) : ℝ :=
  if i = start1 ∨ i = start2 then 0 else if i = a ∨ i = b then 1 else 2
theorem legal : (gold size).accepts input := by
  refine ⟨zero_lt_one, fun _ => le_rfl, fun _ => le_rfl, ?_, rfl, rfl⟩
  intro i j h
  simp only [input, arc, decide_eq_true_eq] at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
theorem violation : ¬ (gold size).feasible input plan := by
  intro hx
  have h := (hx.2.2.2.1 start1 start1 (0 : Fin 1) rfl).1
  exact Bool.noConfusion h
end OrtopiaInactiveArc
open OrtopiaInactiveArc
"""

_P0047_BRANCH = r"""  | ortopia_try 2400000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold size) (b := submitted size)
      input plan legal ?_ ?_ (h size)
    · refine ⟨⟨rank, ?_⟩, ?_⟩
      · intro k i
        constructor
        · simp only [rank, size]
          split_ifs <;> norm_num
        · intro j h
          simp only [input, arc, decide_eq_true_eq] at h
          rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
            norm_num [rank, input, arc, plan, size, start1, start2, end1, end2, a, b,
              show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 0 by decide,
              show (3 : Fin 4) ≠ 2 by decide]
      · have cut (i j : node) : (if arc i j = true then (1 : ℝ) else 0) ≤ 1 := by
          split <;> simp
        simp [input, plan, size, Fin.sum_univ_one, Fin.eq_zero, cut]
        have f : (Finset.filter (fun x : node => arc a x = true) Finset.univ).card = 1 := by decide
        have g : (Finset.filter (fun x : node => arc b x = true) Finset.univ).card = 1 := by decide
        simp only [f, g, sub_self, and_true, true_and, and_self]
        decide
    · rintro ⟨x, hx, heq, _⟩
      change x = plan at heq
      subst x
      exact violation hx
"""


def alternatives(pid):
    if pid == "P0015":
        return (), _P0015_HELPERS, _P0015_BRANCH
    if pid == "P0023":
        return (), _P0023_HELPERS, _P0023_BRANCH
    if pid == "P0028":
        return (), _P0028_HELPERS, _P0028_BRANCH
    if pid == "P0030":
        return (), _P0030_HELPERS, _P0030_BRANCH
    if pid == "P0034":
        return (), _P0034_HELPERS, _P0034_BRANCH
    if pid == "P0047":
        return ("Mathlib.Tactic.NormNum", "Mathlib.Tactic.SplitIfs",), _P0047_HELPERS, _P0047_BRANCH
    return (), "", ""

