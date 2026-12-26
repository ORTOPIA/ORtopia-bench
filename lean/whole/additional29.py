"""Transport and boundary proofs for routing, energy and robust staffing."""

# Exchange predecessor-based opening inventory with the first-day and
# next-day conditions. A visit is equivalent to a positive outgoing count.
_TRANSPORT = """
open scoped BigOperators

private theorem visitCount {ι : Type} [Fintype ι] (u : ι → Bool) (b : Bool) (m : Nat) :
    ((∑ j, if u j then (1 : ℝ) else 0) ≤ (m : ℝ) ∧ (b = true ↔ ∃ j, u j = true)) ↔
    ((if b then (1 : ℝ) else 0) ≤ (∑ j, if u j then (1 : ℝ) else 0) ∧
     (∑ j, if u j then (1 : ℝ) else 0) ≤ (m : ℝ) * (if b then 1 else 0)) := by
  by_cases e : ∃ j, u j = true
  · obtain ⟨j,hj⟩ := e
    have hp : 0 < (Finset.univ.filter (fun k => u k = true)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have low : 1 ≤ (Finset.univ.filter (fun k => u k = true)).card := hp
    have ex : ∃ j, u j = true := ⟨j,hj⟩
    cases b <;> simp [ex,hp,low]
  · have h (j) : u j = false := Bool.eq_false_iff.mpr (fun h => e ⟨j,h⟩)
    cases b <;> simp [h]

private theorem openingStock {n : Nat} (t : Fin (n+1)) (a : ℝ) (x : Fin (n+1) → ℝ)
    (P : ℝ → Prop) :
    P (if t.val = 0 then a else x ⟨t.val - 1, by omega⟩) ↔
      ((t.val = 0 → P a) ∧ ∀ u : Fin (n+1), u.val + 1 = t.val → P (x u)) := by
  constructor
  · intro hp
    constructor
    · intro h
      simpa [h] using hp
    · intro u h
      have hn : t.val ≠ 0 := by omega
      rw [if_neg hn] at hp
      have e : (⟨t.val - 1, by omega⟩ : Fin (n+1)) = u := Fin.ext (by simp; omega)
      rwa [e] at hp
  · intro h
    split
    · exact h.1 (by assumption)
    · exact h.2 _ (by simp; omega)

private theorem zeroIndicator (b : Bool) : ((if b then (1 : ℝ) else 0) = 0) ↔ b = false := by
  cases b <;> simp
"""
_TRANSPORT_BRANCH = """  | ortopia_try 6500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd y v
    have symm (i : WholeReference.V p) : d.distance i 0 = d.distance 0 i :=
      (hd.2.2.1 i 0).2.1
    have nonzero (i : WholeReference.Source p) : i.val ≠ 0 ↔ i ≠ 0 :=
      not_congr ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
    have transfer (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have stock (i : WholeReference.Source p) (k : Fin 7) (t : WholeReference.T p) :=
        openingStock t (d.initial i k) (x.stock i k)
          (fun m => x.stock i k t = m + x.flow i k.castSucc t - x.flow i k.succ t)
      have move (i : WholeReference.Source p) (k : Fin 7) (t : WholeReference.T p)
          (j : WholeReference.V p) :=
        openingStock t (d.initial i k) (x.stock i k) (fun m =>
          let z : ℝ := if x.visited t j then 1 else 0
          x.flow i k.succ t ≤ d.bigM*z ∧ x.flow i k.succ t ≤ m ∧
            m - d.bigM*(1-z) ≤ x.flow i k.succ t)
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hd [morning, lab, shipPrev, processPrev, bit, inside]
      simp only [symm, ← two_mul, zeroIndicator, nonzero]
      constructor
      · rintro ⟨arcs,miles,budget,week,hub,deg,lab,out,bounds,steps,arrive,ship,proc,inv,pos⟩
        refine ⟨fun t i => (arcs t i).1, fun t i h => ⟨(deg t i h).2,(deg t i h).1⟩, ?_, lab, ?_, ?_, ?_, ?_,
          ?_, ?_, miles, ⟨budget,week⟩, arrive, fun i k t =>
          ⟨(inv i k t).1, (stock i k t).mp (inv i k t).2⟩, pos,
          fun i t => (move i 0 t i.castSucc).mp (ship i 0 t),
          fun i t => (move i 2 t (Fin.last (p.clinics+1))).mp (ship i 1 t),
          fun i t => (move i 4 t (Fin.last (p.clinics+1))).mp (ship i 2 t),
          fun i t => (move i 6 t i.castSucc).mp (ship i 3 t),
          fun i t => proc i 0 t, fun i t => proc i 1 t, fun i t => proc i 2 t⟩
        · intro t
          exact ⟨(hub t).1.symm, (visitCount (x.arc t 0) (x.visited t 0) (d.couriers t)).mp (hub t).2⟩
        · intro t i h
          exact ((arcs t i).2 (fun z => h.2 ⟨h.1, z.resolve_left h.1⟩)).1
        · intro t i j h
          exact ((arcs t i).2 (fun z => h.1.2 ⟨h.1.1, z.resolve_left h.1.1⟩)).2 j
        · intro t i h
          exact bounds t i h.1 (.inr h.2)
        · intro t i h
          apply out
          by_cases hi : i = 0
          · exact .inl hi
          · exact .inr (fun z => h ⟨hi,z.resolve_left hi⟩)
        · intro t i j h
          exact (steps t i j h.1.1 h.2.1.1 h.2.2 (.inr h.1.2) (.inr h.2.1.2)).1
        · intro t i j h
          exact (steps t i j h.1.1 h.2.1.1 h.2.2 (.inr h.1.2) (.inr h.2.1.2)).2
      · rintro ⟨loop,deg,hub,lab,vis,arcs,bounds,out,order,dist,miles,⟨budget,week⟩,
          arrive,inv,pos,s0,s1,s2,s3,q0,q1,q2⟩
        refine ⟨?_,miles,budget,week,?_,fun t i h => ⟨(deg t i h).2,(deg t i h).1⟩,lab,?_,?_,?_,arrive,?_,?_,
          fun i k t => ⟨(inv i k t).1, (stock i k t).mpr (inv i k t).2⟩,pos⟩
        · intro t i
          refine ⟨loop t i, ?_⟩
          intro h
          have hi := fun e => h (.inl e)
          have hn := fun z => h (.inr z)
          refine ⟨vis t i ⟨hi, fun a => hn a.2⟩, ?_⟩
          intro j
          by_cases e : i = j
          · subst j
            exact ⟨loop t i,loop t i⟩
          · exact arcs t i j ⟨⟨hi,fun a => hn a.2⟩,e⟩
        · intro t
          exact ⟨(hub t).1.symm, (visitCount (x.arc t 0) (x.visited t 0) (d.couriers t)).mpr (hub t).2⟩
        · intro t i h
          exact out t i (fun a => h.elim a.1 (fun n => n (.inr a.2)))
        · intro t i hi h
          exact bounds t i ⟨hi,h.resolve_left hi⟩
        · intro t i j hi hj e ai aj
          exact ⟨order t i j ⟨⟨hi,ai.resolve_left hi⟩,⟨hj,aj.resolve_left hj⟩,e⟩,
            dist t i j ⟨⟨hi,ai.resolve_left hi⟩,⟨hj,aj.resolve_left hj⟩,e⟩⟩
        · intro i a t
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
          · exact (move i 0 t i.castSucc).mpr (s0 i t)
          · exact (move i 2 t (Fin.last (p.clinics+1))).mpr (s1 i t)
          · exact (move i 4 t (Fin.last (p.clinics+1))).mpr (s2 i t)
          · exact (move i 6 t i.castSucc).mpr (s3 i t)
        · intro i a t
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
          · exact q0 i t
          · exact q1 i t
          · exact q2 i t
    have cost (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
      simp only [gold, submitted, WholeReference.model, Nat.cast_succ]
    constructor
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,(transfer x).mp hx,hp,(cost x).symm.trans hv⟩
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,(transfer x).mpr hx,hp,(cost x).trans hv⟩
"""

# Use an explicitly signed storage interval. The reference permits negative
# inventory. A separate nonnegative inventory condition changes the graph.
_ENERGY = """
private abbrev oneNode : GParam := ⟨1, 1, 1⟩
private def signedStore : GInput oneNode :=
  ⟨fun _ => 0, fun _ => none, fun _ => 1, 1, fun _ => 0, fun _ => 0,
   fun _ => 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, -1, 1, none,
   false, 0, fun i => if i.val = 0 then 0 else 1, fun _ => 0⟩
private def discharge : GPlan oneNode :=
  ⟨fun _ => 0, fun _ => 1, fun _ => false, fun _ => false, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 1, fun _ => -1⟩
"""
_ENERGY_BRANCH = """  | ortopia_try 850000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.refOnly (a := gold oneNode) (b := submitted oneNode) signedStore discharge ?_ ?_ ?_ (eqv oneNode)
    · refine ⟨Nat.zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_,
        fun _ => ⟨iff_of_true rfl rfl, zero_le_one⟩, fun _ _ h => (by cases h), ?_,
        fun i hi => False.elim (hi (fun _ h => by cases h))⟩
      · intro m
        rw [show m = (0 : Fin 1) from Subsingleton.elim ..]
        exact zero_lt_one
      · simp [signedStore, oneNode, WholeReference.N, Fin.sum_univ_one]
    · simp only [gold, WholeReference.model]
      ortopia_open eqv [bit, previous, pwl, isLeaf]
      norm_num [signedStore, oneNode, discharge, Option.elim, WholeReference.N, WholeReference.T]
    · rintro ⟨y,hy,hp,_⟩
      change y = discharge at hp
      subst y
      have bad := (hy.1.2 (0 : Fin 1)).2.2.2.2.1
      change (0 : ℝ) ≤ -1 at bad
      norm_num at bad
"""


# The dispatch is an auxiliary policy. A minimizer exists because the
# call set is finite and includes the empty call. The demand set is finite
# as well, and the continuous bill attains a maximum on each closed box.
_STAFF = """
open scoped BigOperators
namespace StaffCost
open WholeReference
variable {p : Parameter}

def peak (s : Set ℝ) : ℝ := Classical.epsilon (fun a => a ∈ s ∧ ∀ b ∈ s, b ≤ a)
def least (s : Set ℝ) : ℝ := Classical.epsilon (fun a => a ∈ s ∧ ∀ b ∈ s, a ≤ b)

theorem peakSup {s : Set ℝ} (h : ∃ a, a ∈ s ∧ ∀ b ∈ s, b ≤ a) : peak s = sSup s := by
  have hs : IsGreatest s (peak s) := by
    have hx : peak s ∈ s ∧ ∀ b ∈ s, b ≤ peak s := Classical.epsilon_spec h
    exact ⟨hx.1, fun b hb => hx.2 b hb⟩
  exact hs.csSup_eq.symm

def demands (d : Input p) (n : Demand p) :=
  ∃ f : S p → ℝ, (∀ s, (n s : ℝ) = d.forecast s + f s * d.deviation s ∧ |f s| ≤ 1) ∧
    (∑ s, |f s|) ≤ d.budget

def budgets (d : Input p) (n : Demand p) :=
  ∃ f : S p → ℝ, (∀ s, -1 ≤ f s ∧ f s ≤ 1) ∧ (∑ s, |f s|) ≤ d.budget ∧
    ∀ s, (n s : ℝ) = d.forecast s + d.deviation s * f s

theorem sameDemand (d : Input p) (n : Demand p) : demands d n ↔ budgets d n := by
  constructor
  · rintro ⟨f,h,b⟩
    exact ⟨f,fun i => abs_le.mp (h i).2,b,fun i => by rw [mul_comm]; exact (h i).1⟩
  · rintro ⟨f,h,b,e⟩
    exact ⟨f,fun i => ⟨by rw [mul_comm]; exact e i, abs_le.mpr (h i)⟩,b⟩

theorem finiteDemand (d : Input p) (hd : ∀ s, 0 ≤ d.deviation s) :
    {n | demands d n}.Finite := by
  choose m hm using fun i => exists_nat_gt (d.forecast i + d.deviation i)
  let project : ((i : S p) → Fin (m i)) → Demand p := fun z i => (z i).val
  apply (Set.finite_range project).subset
  intro n hn
  obtain ⟨f,h,_⟩ := hn
  have bound (i : S p) : n i < m i := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [(h i).1]
    exact lt_of_le_of_lt (add_le_add_left (mul_le_of_le_one_left (hd i) (abs_le.mp (h i).2).2) _) (hm i)
  exact ⟨fun i => ⟨n i,bound i⟩,rfl⟩

theorem finitePeak {α : Type} {s : Set α} (hs : s.Finite) (ne : s.Nonempty) (f : α → ℝ) :
    peak {a | ∃ n ∈ s, a = f n} = sSup {a | ∃ n ∈ s, a = f n} := by
  apply peakSup
  obtain ⟨n, hn, hm⟩ := hs.toFinset.exists_max_image f (by simpa using ne)
  refine ⟨f n, ⟨n, hs.mem_toFinset.mp hn, rfl⟩, ?_⟩
  rintro _ ⟨m, h, rfl⟩
  exact hm m (hs.mem_toFinset.mpr h)

def low (d : Input p) (n : Demand p) : Bill p := fun i => d.lowSlope * (n i : ℝ) + d.lowOffset i
def high (d : Input p) (n : Demand p) : Bill p := fun i => d.highSlope * (n i : ℝ) + d.highOffset i
def box (d : Input p) (n : Demand p) (b : Bill p) := ∀ i, low d n i ≤ b i ∧ b i ≤ high d n i
def bill (d : Input p) (hours b : Bill p) :=
  ∑ i, (d.overtime * max (b i - hours i) 0 + d.idleTime * max (hours i - b i) 0)

theorem worstBill (d : Input p) (n : Demand p) (hours : Bill p) (h : low d n ≤ high d n) :
    peak {v | ∃ b, box d n b ∧ v = bill d hours b} =
    sSup {v | ∃ b, box d n b ∧ v = bill d hours b} := by
  apply peakSup
  have hc : Continuous (bill d hours) := by
    apply continuous_finset_sum
    intro i _
    exact (continuous_const.mul (((continuous_apply i).sub continuous_const).max continuous_const)).add
      (continuous_const.mul ((continuous_const.sub (continuous_apply i)).max continuous_const))
  have he : (Set.Icc (low d n) (high d n)).Nonempty := ⟨_, le_rfl,h⟩
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn he hc.continuousOn
  refine ⟨bill d hours b, ⟨b,fun i => ⟨hb.1 i,hb.2 i⟩,rfl⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply hmax
  exact ⟨fun i => (hz i).1, fun i => (hz i).2⟩

def nb (b : Bool) := if b then (1 : Nat) else 0
def rb (b : Bool) := if b then (1 : ℝ) else 0

theorem convertBit (b : Bool) : (nb b : ℝ) = rb b := by cases b <;> simp [nb,rb]

theorem orderBit (a b c : Bool) : nb a + nb c ≤ nb b + 1 ↔ rb a ≤ rb b + 1 - rb c := by
  rw [le_sub_iff_add_le, ← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_add, Nat.cast_one, convertBit]

def basic (d : Input p) (x : Plan p) :=
  (∀ i s, nb (x.regular i s) ≤ nb (d.available i) ∧ nb (x.regular i s) ≤ nb (d.eligible i s)) ∧
  (∀ i, nb (x.onCall i) ≤ nb (d.available i) ∧
    nb (x.onCall i) ≤ ∑ s, nb (d.eligible i s) ∧
    nb (x.onCall i) + (∑ s, nb (x.regular i s)) ≤ 1) ∧
  ∀ i j, nb (x.onCall j) + nb (d.priority i j) ≤ nb (x.onCall i) + 1

theorem firstStage (d : Input p) (x : Plan p) : (WholeReference.model p).feasible d x ↔ basic d x := by
  have days (i) :
      rb (x.onCall i) ≤ ∑ s, rb (d.available i) * rb (d.eligible i s) ↔
      nb (x.onCall i) ≤ nb (d.available i) ∧ nb (x.onCall i) ≤ ∑ s, nb (d.eligible i s) := by
    rw [← Finset.mul_sum]
    cases a : d.available i <;> cases h : x.onCall i <;> simp [nb, rb]
  have reg (i s) :
      rb (x.regular i s) ≤ rb (d.available i) * rb (d.eligible i s) ↔
      nb (x.regular i s) ≤ nb (d.available i) ∧ nb (x.regular i s) ≤ nb (d.eligible i s) := by
    cases d.available i <;> cases d.eligible i s <;> cases x.regular i s <;> simp [nb,rb]
  have lim (i) : rb (x.onCall i) + (∑ s, rb (x.regular i s)) ≤ 1 ↔
      nb (x.onCall i) + (∑ s, nb (x.regular i s)) ≤ 1 := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_one,convertBit]
  constructor
  · rintro ⟨hr,ha,hp,hl⟩
    exact ⟨fun i s => (reg i s).mp (hr i s),
      fun i => ⟨((days i).mp (ha i)).1, ((days i).mp (ha i)).2, (lim i).mp (hl i)⟩,
      fun i j => (orderBit ..).mpr (hp i j)⟩
  · rintro ⟨hr,h,hp⟩
    exact ⟨fun i s => (reg i s).mpr (hr i s), fun i => (days i).mpr ⟨(h i).1,(h i).2.1⟩,
      fun i j => (orderBit ..).mp (hp i j), fun i => (lim i).mpr (h i).2.2⟩

def can (d : Input p) (x : Plan p) (q : Call p) :=
  (∀ i s, rb (q i s) ≤ rb (x.onCall i)) ∧
  (∀ i j s, rb (q j s) ≤ rb (q i s) + 1 - rb (d.priority i j)) ∧
  ∀ i, (∑ s, rb (q i s)) ≤ 1

def allowed (d : Input p) (x : Plan p) (q : Call p) :=
  (∀ i, (∑ s, nb (q i s)) ≤ nb (x.onCall i)) ∧
  ∀ i j s, nb (q j s) + nb (d.priority i j) ≤ nb (q i s) + 1

theorem sameCall (d : Input p) (x : Plan p) (q : Call p) : can d x q ↔ allowed d x q := by
  have cap (i) : (∑ s, nb (q i s)) ≤ nb (x.onCall i) ↔ (∑ s, rb (q i s)) ≤ rb (x.onCall i) := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_sum,convertBit]
  constructor
  · rintro ⟨h,hp,l⟩
    refine ⟨fun i => (cap i).mpr ?_, fun i j s => (orderBit ..).mpr (hp i j s)⟩
    cases e : x.onCall i
    · have z (s) : rb (q i s) = 0 := by
        have hi := h i s
        rw [e] at hi
        exact le_antisymm hi (by cases q i s <;> simp [rb])
      simp only [z, Finset.sum_const_zero]
      exact le_rfl
    · exact l i
  · rintro ⟨h,hp⟩
    refine ⟨?_, fun i j s => (orderBit ..).mp (hp i j s), ?_⟩
    · intro i s
      exact le_trans (Finset.single_le_sum (f := fun j => rb (q i j))
        (fun j _ => by simp [rb]; split <;> simp) (Finset.mem_univ s)) ((cap i).mp (h i))
    · intro i
      exact le_trans ((cap i).mp (h i)) (by cases x.onCall i <;> simp [rb])

def clinical (d : Input p) (x : Plan p) (q : Call p) : Bill p :=
  fun i => ∑ j, (d.regularHours * rb (x.regular j i) + d.callHours * rb (q j i))

def scheduled (d : Input p) (x : Plan p) (q : Call p) : Bill p :=
  fun i => d.regularHours * ((∑ j, nb (x.regular j i) : Nat) : ℝ) +
           d.callHours * ((∑ j, nb (q j i) : Nat) : ℝ)

def objective (d : Input p) (x : Plan p) (n : Demand p) (q : Call p) :=
  (d.calledFee * (∑ i, ∑ s, rb (q i s)) +
    d.idleCallFee * ∑ i, (rb (x.onCall i) - ∑ s, rb (q i s))) +
  peak {v | ∃ b, box d n b ∧ v = bill d (clinical d x q) b}

def amount (d : Input p) (x : Plan p) (n : Demand p) (q : Call p) :=
  (∑ i, (d.calledFee * ((∑ s, nb (q i s) : Nat) : ℝ) +
    d.idleCallFee * ((nb (x.onCall i) : ℝ) - ((∑ s, nb (q i s) : Nat) : ℝ)))) +
  sSup {v | ∃ b, box d n b ∧ v = bill d (scheduled d x q) b}

theorem sameAmount (d : Input p) (x : Plan p) (n : Demand p) (q : Call p)
    (h : low d n ≤ high d n) : objective d x n q = amount d x n q := by
  have e : clinical d x q = scheduled d x q := by
    funext i
    simp only [clinical, scheduled, Nat.cast_sum, convertBit, Finset.mul_sum, Finset.sum_add_distrib]
  unfold objective amount
  rw [e, worstBill d n _ h]
  simp only [Nat.cast_sum, convertBit, Finset.mul_sum, Finset.sum_add_distrib]

def best (d : Input p) (x : Plan p) (n : Demand p) :=
  least {v | ∃ q, can d x q ∧ v = objective d x n q}

theorem optimizer (d : Input p) (x : Plan p) (n : Demand p) :
    ∃ q, can d x q ∧ best d x n = objective d x n q ∧
      ∀ z, can d x z → best d x n ≤ objective d x n z := by
  let choices := {q | can d x q}
  have nonempty : choices.Nonempty := by
    refine ⟨fun _ _ => false, ?_⟩
    refine ⟨fun i _ => ?_, fun i j _ => ?_, fun _ => by simp [rb]⟩
    · cases x.onCall i <;> simp [rb]
    · cases d.priority i j <;> simp [rb]
  have hf : choices.Finite := Set.toFinite _
  obtain ⟨q,hq,hmin⟩ := hf.toFinset.exists_min_image (objective d x n) (by
    obtain ⟨z,hz⟩ := nonempty
    exact ⟨z,hf.mem_toFinset.mpr hz⟩)
  let vals := {v | ∃ q, can d x q ∧ v = objective d x n q}
  have attained : ∃ a, a ∈ vals ∧ ∀ b ∈ vals, a ≤ b := by
    refine ⟨_, ⟨q,hf.mem_toFinset.mp hq,rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmin z (hf.mem_toFinset.mpr hz)
  have ok : best d x n ∈ vals ∧ ∀ b ∈ vals, best d x n ≤ b := Classical.epsilon_spec attained
  obtain ⟨z,hz,cost⟩ := ok.1
  exact ⟨z,hz,cost,fun a ha => ok.2 _ ⟨a,ha,rfl⟩⟩

def optimal (d : Input p) (x : Plan p) (policy : Demand p → Call p) :=
  (∀ n, budgets d n → allowed d x (policy n)) ∧
  ∀ n, budgets d n → ∀ q, allowed d x q → amount d x n (policy n) ≤ amount d x n q

def reported (d : Input p) (x : Plan p) (policy : Demand p → Call p) :=
  sSup {v | ∃ n, budgets d n ∧ v = amount d x n (policy n)}

theorem dispatch (d : Input p) (x : Plan p)
    (ranges : ∀ n, demands d n → low d n ≤ high d n) :
    ∃ f, optimal d x f := by
  choose f hf using optimizer d x
  refine ⟨f,fun n _ => (sameCall ..).mp (hf n).1, ?_⟩
  intro n hn q hq
  have e := sameAmount d x n
  have r := ranges n ((sameDemand ..).mpr hn)
  rw [← e _ r, ← e _ r, ← (hf n).2.1]
  exact (hf n).2.2 q ((sameCall ..).mpr hq)

theorem align (d : Input p) (x : Plan p)
    (hd : ∀ i, 0 ≤ d.deviation i) (ne : ∃ n, demands d n)
    (ranges : ∀ n, demands d n → low d n ≤ high d n)
    (f : Demand p → Call p) (hf : optimal d x f) :
    (WholeReference.model p).value d x = reported d x f := by
  have value (n) (hn : demands d n) : best d x n = amount d x n (f n) := by
    obtain ⟨q,hq,eq,hmin⟩ := optimizer d x n
    have h := (sameDemand ..).mp hn
    have e := ranges n hn
    apply le_antisymm
    · rw [← sameAmount _ _ _ _ e]
      exact hmin _ ((sameCall ..).mpr (hf.1 n h))
    · rw [eq, sameAmount _ _ _ _ e]
      exact hf.2 n h q ((sameCall ..).mp hq)
  have sets : {v | ∃ n, demands d n ∧ v = best d x n} =
      {v | ∃ n, budgets d n ∧ v = amount d x n (f n)} := by
    ext v
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨n,(sameDemand ..).mp hn,value n hn⟩
    · rintro ⟨n,hn,rfl⟩
      have h := (sameDemand ..).mpr hn
      exact ⟨n,h,(value n h).symm⟩
  exact (finitePeak (finiteDemand d hd) ne (best d x)).trans (congrArg sSup sets)
end StaffCost

open StaffCost
"""
_STAFF_BRANCH = """  | ortopia_try 5000000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      obtain ⟨_,_,_,_,_,_,dev,_,_,ne,bills⟩ := hd
      have ranges : ∀ n, demands d n → low d n ≤ high d n :=
        fun n hn s => (bills n hn s).2
      obtain ⟨f,hf⟩ := dispatch d x ranges
      refine ⟨(x,f), ?_, rfl, ?_⟩
      · exact And.intro ((firstStage d x).mp hx) hf
      · exact (align d x (fun i => (dev i).2) ne ranges f hf).symm
    · intro d hd y hy
      obtain ⟨_,_,_,_,_,_,dev,_,_,ne,bills⟩ := hd
      have ranges : ∀ n, demands d n → low d n ≤ high d n :=
        fun n hn s => (bills n hn s).2
      change basic d y.1 ∧ optimal d y.1 y.2 at hy
      exact ⟨y.1,(firstStage d y.1).mpr hy.1,rfl,
        align d y.1 (fun i => (dev i).2) ne ranges y.2 hy.2⟩
"""


def alternatives(pid):
    if pid == "P0008":
        return (), _TRANSPORT, _TRANSPORT_BRANCH
    if pid == "P0013":
        return (), _ENERGY, _ENERGY_BRANCH
    if pid == "P0025":
        return (("Mathlib.Topology.Instances.Real", "Mathlib.Topology.Algebra.Order.Compact"),
                _STAFF, _STAFF_BRANCH)
    return (), "", ""
