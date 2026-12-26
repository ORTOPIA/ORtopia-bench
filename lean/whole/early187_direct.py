"""Direct lifts with problem-specific range, index and value normal forms.

Only local subproofs and row hints are supplied here. A proposal which does
not discharge *both* observation/value transfers backtracks to the next one.
"""


def _unfold(names):
    return ", ".join("WholeReference." + name for name in names.split())


def _steps(steps, n):
    return "\n".join(" "*n + s if s else s for s in steps.strip().splitlines()) + "\n" if steps.strip() else ""


def lift(*, private="", public="", lemmas="", rules="", value="rfl",
         fw="x", bw="x", fwd="", bwd="", normal="", observation="rfl",
         imports=(), helpers="", special="", scoped=""):
    """Give explicit witnesses before asking the row solver for residual goals."""
    ds = "gold, WholeReference.model, submitted"
    if public:
        ds += ", " + _unfold(public)
    matches = "ge_iff_le,gt_iff_lt,and_imp,forall_and"
    if rules:
        matches += ", " + rules
    select = ("ortopia_open hx [" + ", ".join(private.split()) + "]") if private else ""
    if fw == "x" and bw == "x" and observation == "rfl":
        vt = "have valueTransfer (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)\n" \
             "    (hx : (gold p).feasible d x) : (gold p).value d x = (submitted p).value d x := by\n"
        vt += _steps(value, 2)
        vproofs = "exact (valueTransfer d hd x hx).symm", "exact valueTransfer d hd x hy"
    else:
        vt = ""
        vproofs = value, value
    def direction(witness, extra, equality, back):
        prefix = "    · intro d hd x hx\n"
        prefix += _steps(extra, 6)
        prefix += "      have hy : (" + ("gold" if back else "submitted") + f" p).feasible d ({witness}) := by\n"
        prefix += _steps(f"simp only [{ds}] at hx ⊢", 8)
        prefix += _steps(select, 8)
        prefix += _steps(normal, 8)
        prefix += _steps(f"try simp only [{matches}] at hx ⊢", 8)
        prefix += _steps(special, 8)
        prefix += "        first\n        | exact hx\n        | ortopia_from hx\n" \
                  "        | have facts := And.intro hx hd\n          ortopia_from facts\n"
        prefix += "      refine ⟨_, hy, ?_, ?_⟩\n"
        prefix += "      · " + observation.replace("\n", "\n        ") + "\n"
        prefix += "      · " + equality.replace("\n", "\n        ") + "\n"
        return prefix
    proof = ("  | ortopia_try 2600000 =>\n    apply Pilot.Finding.equivalent\n    intro p\n"
             + _steps(lemmas, 4) + _steps(vt, 4)
             + "    apply PlanGraph.equivalentOfTransfers\n    · rfl\n"
             + direction(fw, fwd, vproofs[0], False)
             + direction(bw, bwd, vproofs[1], True))
    if scoped:
        proof = proof.replace("    intro p\n", "    intro p\n" + _steps(scoped,4),1)
    if "sequenceRow" in private or "siteLoad" in public or "siteWork" in public:
        proof = proof.replace("ortopia_try 2600000", "ortopia_try 97000", 1)
    return tuple(imports), helpers, proof


# All equalities below are proved, including the total-real square root at
# negative arguments and the empty or boundary cases of indicator functions.
_ROOT = r"""
have root (z : ℝ) :
    (if h : ∃ t : ℝ, 0 ≤ t ∧ t*t = z then Classical.choose h else 0) = Real.sqrt z := by
  by_cases h : ∃ t : ℝ, 0 ≤ t ∧ t*t = z
  · rw [dif_pos h]
    obtain ⟨ha, hb⟩ := Classical.choose_spec h
    exact (Real.sqrt_mul_self ha).symm.trans (congrArg Real.sqrt hb)
  · rw [dif_neg h]
    exact (Real.sqrt_eq_zero_of_nonpos (le_of_not_ge (fun hp : 0 ≤ z =>
      h ⟨Real.sqrt z, Real.sqrt_nonneg _, Real.mul_self_sqrt hp⟩))).symm
"""

_BITS = r"""
have toReal (b : Bool) :
    (↑(if b then (1:ℕ) else 0) : ℝ) = (if b then 1 else 0) := by cases b <;> simp
have boolLe (b c : Bool) :
    ((if b then (1:ℝ) else 0) ≤ (if c then 1 else 0)) ↔ (b = true → c = true) := by
  cases b <;> cases c <;> simp
have boolZero (b : Bool) :
    ((if b then (1:ℝ) else 0) = 0) ↔ b = false := by cases b <;> simp
have boolOne (b : Bool) :
    ((if b then (1:ℝ) else 0) = 1) ↔ b = true := by cases b <;> simp
"""
_BIT = "toReal,boolLe,boolZero,boolOne"

# Shift one masked membership condition through a finite linear combination.
_GUARDS = r"""
have masked {α : Type} [Fintype α] (q : Prop) [Decidable q] (f : α → ℝ) :
    (∑ i, if q then f i else 0) = if q then ∑ i, f i else 0 := by
  by_cases h : q <;> simp [h]
have pushed (q : Prop) [Decidable q] (a b : ℝ) :
    a * (if q then b else 0) = if q then a*b else 0 := by split <;> simp
"""
_GUARD = "pushed,masked"

# Swap blocks (rows of a two-dimensional matrix, or categories of costs).
_SUMS = r"""
have cycle3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
have block4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  refine Eq.trans ?_ (cycle3 (fun i k l => ∑ j, f i j k l))
  exact Finset.sum_congr rfl fun i _ => cycle3 (f i)
"""

def alternatives(pid):
    if pid == "P0004":
        return lift(private="service arrival travel inBatch onChain utilization total root",
            imports=("Mathlib.Data.Real.Sqrt",), lemmas=_ROOT + r"""
have batch (h : 0 < p.batchSize) (i j : ℕ) :
    i / p.batchSize = j ↔ j * p.batchSize ≤ i ∧ i < (j+1)*p.batchSize := by
  rw [← Nat.le_div_iff_mul_le h, ← Nat.div_lt_iff_lt_mul h]
  omega
""", normal="try simp only [batch hd.2.2.1] at hx ⊢",
            rules="root,Finset.sum_filter,pow_two,Nat.cast_add,Nat.cast_one",
            value=r"""
simp only [gold,WholeReference.model,submitted]
ortopia_open hx [service,travel,inBatch,total,root]
simp only [batch hd.2.2.1,root,Finset.sum_filter,pow_two,Nat.cast_add,Nat.cast_one] <;> rfl
""")
    if pid == "P0026":
        return lift(private="bit cc mag between trigBound trigEnvelopes corners voltageCuts line",
            rules="pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ext_iff",
            value=r"""
simp only [gold,WholeReference.model,submitted]
ortopia_open hx [bit]
apply Finset.sum_congr rfl
intro g _
cases h : d.leafLine (d.generatorBus g) <;> simp [h,pow_two]
""")
    if pid == "P0068":
        return lift(private="bit ceilInteger minCost arcSum",
            lemmas=r"""
have minimum {α : Type} [Fintype α] (c : α → ℝ) (a : α) :
    Classical.epsilon (fun v => (∃ i, c i = v) ∧ ∀ i, v ≤ c i) = sInf (Set.range c) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c ⟨a,Finset.mem_univ _⟩
  have hm := Classical.epsilon_spec (p:=fun v => (∃ i, c i = v) ∧ ∀ i, v ≤ c i)
    ⟨c i,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _)⟩
  symm
  apply IsLeast.csInf_eq
  exact ⟨hm.1,by rintro _ ⟨k,rfl⟩; exact hm.2 k⟩
have rounded (r : ℝ) : Classical.epsilon (fun z : ℤ => (z:ℝ)-1 < r ∧ r ≤ z) = ⌈r⌉ := by
  have hz := Classical.epsilon_spec (p:=fun z : ℤ => (z:ℝ)-1 < r ∧ r ≤ z)
    ⟨⌈r⌉, Int.ceil_lt_add_one r |> (sub_lt_iff_lt_add.mpr),Int.le_ceil r⟩
  exact (Int.ceil_eq_iff.mpr hz).symm
""", rules="rounded,Finset.mem_image,Fin.succ_inj,Fin.val_eq_zero_iff",
            value=r"""
have i : Fin p.stations := ⟨0,hd.1⟩
have a : WholeReference.Arc p := ⟨(0,i.succ),Fin.ne_of_val_ne (by simp)⟩
simp only [gold,WholeReference.model,submitted]
ortopia_open hx [minCost,bit]
rw [minimum d.distanceCost a]
""")
    if pid == "P0071":
        return lift(private="timeAt change tick lastStage inWindow bit",
            lemmas=r"""
have tickOutside (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x)
    (f : WholeReference.F p) (j : WholeReference.Stage f) (t : ℤ)
    (h : ¬ (d.low f j ≤ t ∧ t ≤ d.high f j)) : x f j t = x f j (t-1) := by
  by_cases a : t < d.low f j
  · rw [(hx.1 f j t).1 a,(hx.1 f j (t-1)).1 (by omega)]
  rw [(hx.1 f j t).2 (by omega),(hx.1 f j (t-1)).2 (by omega)]
have switched (b : Bool) : (((if b then 1 else 0 : ℤ)) : ℝ) =
    (if b then 1 else 0) := by cases b <;> simp
""", rules="← Int.cast_le (R:=ℝ),Int.cast_sum,Int.cast_sub,Int.cast_ite,switched",
            value=r"""
simp only [gold,WholeReference.model,submitted]
ortopia_open hx [timeAt,change,tick,lastStage,bit]
simp only [Int.cast_sub,Int.cast_mul,Int.cast_sum,switched]
apply Finset.sum_congr rfl
intro i _
have window (j : WholeReference.Stage i) (t : ℤ) :
    (t:ℝ) * ((if x i j t then 1 else 0) - (if x i j (t-1) then 1 else 0)) =
    if d.low i j ≤ t ∧ t ≤ d.high i j then
      (t:ℝ) * ((if x i j t then 1 else 0) - (if x i j (t-1) then 1 else 0)) else 0 := by
  split
  · rfl
  · rename_i h
    simp [tickOutside d x hx i j t h]
simp only [← window] <;> rfl
""")
    if pid == "P0072":
        return lift(private="trucksUsing mountedCount launchCount arrivals bit", lemmas=_BITS+_GUARDS,
            rules=_BIT+","+_GUARD+",ite_and,ite_self", value=r"""
have valid := hx.1
simp only [gold,WholeReference.model,submitted]
ortopia_open hx [trucksUsing,bit]
congr 1
apply Finset.sum_congr rfl
intro i _
apply Finset.sum_congr rfl
intro j _
by_cases e : d.arc i j = true
· simp [e]
have none (k) : x.drive k i j ≠ true := fun h => e (valid k i j h)
simp [e,none]
""")
    if pid == "P0078":
        return lift(private="bit extra anchor startsIn net flow", lemmas=_GUARDS + r"""
have window (n t i : ℕ) : (i ≤ t ∧ t < i + n) ↔ i ≤ t ∧ t+1-n ≤ i := by omega
""", rules=_GUARD+",window,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_sub",
            normal="try simp only [Nat.add_sub_cancel,Fin.val_mk,Fin.val_succ] at hx ⊢")
    if pid == "P0084":
        return lift(private="origin dest bit count outgoing incoming inside", lemmas=_BITS+_GUARDS,
            rules=_BIT+","+_GUARD+",Sum.elim_inl,Sum.elim_inr,Option.elim_none,Option.elim_some,Finset.sum_filter,ite_and",
            normal="try simp only [Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq] at hx ⊢")
    if pid == "P0087":
        return lift(private="sequenceRow bit loss", lemmas=_BITS+r"""
have exclusivePair (a b : Bool) : (if a then (1:ℝ) else 0) + (if b then 1 else 0) ≤ 1 ↔
    (a = true → b = false) := by cases a <;> cases b <;> norm_num
have share (a b c : Bool) :
    (if a then (1:ℝ) else 0) + (if b then 1 else 0) - 1 ≤ (if c then 1 else 0) ↔
    (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> norm_num
""", rules=_BIT+",exclusivePair,share,sub_le_iff_le_add,Finset.mul_sum,add_assoc",
            imports=("Mathlib.Tactic.NormNum",))
    if pid == "P0094":
        return lift(private="transfer chain startSlot finish tripFeasible countTrips",
            lemmas=r"""
have tripLoad {α : Type} (f : α → ℝ) (ys : List α) :
    (ys.map f).sum = ∑ i : Fin ys.length, f (ys.get i) := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    rw [List.map_cons,List.sum_cons,ih]
    rw [Fin.sum_univ_succ]
    rfl
have noStops {α : Type} (ys : List α) : ys ≠ [] ↔ 0 < ys.length := List.length_pos.symm
""",rules="tripLoad,noStops,Finset.sum_boole,Finset.mem_filter,List.nodup_iff_injective_get",
            value=r"""
simp only [gold,WholeReference.model,submitted]
apply Finset.sum_congr rfl
intro r hr
have q := hx
ortopia_open q [tripDistance]
induction r.visits with
| nil => simp at q ⊢
| cons i ys ih => simp [Fin.sum_univ_succ,ih,add_assoc]
""")
    if pid == "P0104":
        return lift(private="cost bit between electrical nodal responseModes",
            lemmas=_BITS+r"""
have box (x r : ℝ) : |x| ≤ r ↔ -r ≤ x ∧ x ≤ r := abs_le
have magnitude (a b : ℝ) : a*a + b*b = a^2+b^2 := by rw [pow_two,pow_two]
""",rules=_BIT+",box,magnitude,Option.elim_none,Option.elim_some,Finset.sum_sub_distrib")
    if pid == "P0112":
        return lift(private="routeFlows times transfers drove rode bit",
            lemmas=_SUMS+_BITS+_GUARDS,
            rules=_BIT+","+_GUARD+",Finset.sum_sub_distrib,Finset.mul_sum,ite_and",
            value=r"""
simp only [gold,WholeReference.model,submitted]
ortopia_open hx [drove,rode,bit]
rw [cycle3 (fun k i j => d.cost i j * (if d.road i j then
    (if x.drives i j k then (1:ℝ) else 0) else 0))]
rw [block4 (fun k r i j => d.cost i j * d.demand r * (if d.road i j then
    (if x.carries i j k r then (1:ℝ) else 0) else 0))]
rw [Finset.sum_comm (f:=fun k i => x.dwell i k)]
simp only [pushed,masked] <;> rfl
""")
    if pid == "P0114":
        return lift(private="bit number fills bounded", lemmas=_BITS+r"""
have radius (x c r : ℝ) : (c-r ≤ x ∧ x ≤ c+r) ↔ |x-c| ≤ r := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
""",rules=_BIT+",radius,Nat.cast_add,Nat.cast_one,Finset.mul_sum,sub_zero",
            value="simp only [gold,WholeReference.model,submitted,Finset.mul_sum]",imports=("Mathlib.Tactic.Linarith",))
    if pid == "P0124":
        return lift(public="network connection socOk stationOk inbound outbound ready energy chargingTime bit",
            lemmas=_SUMS+_GUARDS, rules=_GUARD+",Finset.mul_sum,Finset.sum_add_distrib,add_assoc",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.objective,WholeReference.bit,
  WholeReference.outbound,WholeReference.inbound]
rw [← cycle3 (fun c i k => d.busCost k * (if x.first c i k then (1:ℝ) else 0))]
simp only [Finset.mul_sum,Finset.sum_mul,add_assoc,mul_assoc] <;> rfl
""")
    if pid == "P0145":
        return lift(public="feasible dispatch stopRules flightFlow throughNode flightsAt visited delivered flag flightLength source sink node",
            lemmas=_BITS+_GUARDS, rules=_BIT+","+_GUARD+",Finset.sum_filter,Finset.mem_filter,Fin.val_succ",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.cost,WholeReference.flag,
  WholeReference.flightLength,WholeReference.node,Finset.mul_sum,Finset.sum_mul,add_assoc,mul_assoc] <;> rfl
""")
    if pid == "P0160":
        return lift(public="routeOk chargeOk chargeTime outflow inflow depot terminal bit",
            lemmas=_BITS+r"""
have skipTerminal {n : ℕ} (e : Fin n) (f : Fin n → ℝ) (hz : f e = 0) :
    (∑ i, f i) = ∑ i, if i ≠ e then f i else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = e <;> simp [h,hz]
""", rules=_BIT+",ite_and,Finset.sum_filter,Finset.mem_filter",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.depot,WholeReference.terminal]
apply Finset.sum_congr rfl
intro v _
congr 1
apply skipTerminal
have h := hx.1 v
simp only [WholeReference.routeOk,WholeReference.chargeOk,WholeReference.terminal] at h
ortopia_from h
""")
    if pid == "P0167":
        return lift(public="feasible thermalOk bit lag", lemmas=r"""
have lagValue {n : ℕ} (f : Fin n → ℝ) (t : Fin n) (k : ℕ) (h : k ≤ t.val) :
    (∑ j, if (j : Fin n).val+k = t.val then f j else 0) =
       f ⟨t.val-k, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  rw [Finset.sum_eq_single (⟨t.val-k,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Fin n)]
  · simp [Nat.sub_add_cancel h]
  · intro j _ hj
    rw [if_neg (by intro he; apply hj; exact Fin.ext (by simp; omega))]
  · simp
""", rules="Nat.cast_add,Nat.cast_one,Fin.val_succ,Finset.sum_mul,Finset.mul_sum,abs_le",
            normal="try simp only [lagValue,Finset.sum_filter] at hx ⊢")
    if pid == "P0168":
        return lift(public="feasible commitmentOk prior flow dispatch bit", lemmas=_BITS+r"""
have vertex {n : ℕ} (f : Fin n → ℝ) (s : Fin n) :
    (∑ j : Fin n, if j.val = s.val then f j else 0) = f s := by
  simp only [Fin.val_inj]
  simp
have signChange (a b lo : ℝ) : -lo ≤ a-b ↔ b-a ≤ lo := by
  rw [← neg_sub b a,neg_le_neg_iff]
""",rules=_BIT+",vertex,signChange,abs_le,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mul_assoc",
            value="simp only [gold,WholeReference.model,submitted,WholeReference.bit]\ncongr 1\nexact Finset.sum_comm")
    if pid == "P0169":
        return lift(public="feasible periodProfit segmentProfit fuelUse gasCost electricityCost holding priorHolding hours bit",
            lemmas=_GUARDS+r"""
have holdings {n : ℕ} (f : Fin n → ℝ) (t : Fin n) :
    (∑ j, if j ≤ t then f j else 0) = (∑ j, if j < t then f j else 0) + f t := by
  rw [← Finset.sum_ite_eq' Finset.univ t f |>.trans (if_pos (Finset.mem_univ t))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j t with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_le,h.not_lt,h.ne']
""",rules=_GUARD+",holdings,Fin.val_inj,Nat.cast_add,Finset.sum_filter",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.periodProfit,
  WholeReference.segmentProfit,WholeReference.fuelUse,WholeReference.gasCost,
  WholeReference.electricityCost,WholeReference.holding,WholeReference.priorHolding,
  WholeReference.hours,WholeReference.bit,Fin.val_inj,holdings,Finset.mul_sum,add_assoc,mul_assoc] <;> rfl
""")
    if pid == "P0173":
        return lift(public="feasible vehicleOk chargerOk energyOk terminalLoad siteLoad bit",
            lemmas=_GUARDS+_BITS, rules=_GUARD+","+_BIT+",Finset.sum_filter,Finset.sum_add_distrib,Finset.mul_sum,add_assoc",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.siteLoad,WholeReference.terminalLoad,
  WholeReference.bit,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,add_assoc,mul_assoc] <;> rfl
""")
    if pid == "P0179":
        return lift(public="feasible ready swaps flag arrivalDelay", lemmas=r"""
have late (a : ℝ) : max 0 a = max a 0 := max_comm _ _
have diffBound (a b c : ℝ) : |a-b| ≤ c ↔ a-b ≤ c ∧ b-a ≤ c := abs_sub_le_iff
""", rules="diffBound,late,Finset.sum_filter,Finset.mem_filter,sub_le_iff_le_add",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.flag,WholeReference.arrivalDelay,
  WholeReference.incrementalFuel,WholeReference.fuel,late,Finset.sum_filter,one_div,pow_two,mul_assoc] <;> rfl
""")
    if pid == "P0181":
        return lift(public="feasible bit",lemmas=_BITS+r"""
have idle (q : Prop) [Decidable q] : 1 - (if q then (1:ℝ) else 0) = if q then 0 else 1 := by
  by_cases h : q <;> simp [h]
have transitiveRow (a b c : Bool) :
    (if a then (1:ℝ) else 0) + (if b then 1 else 0) - 1 ≤ (if c then 1 else 0) ↔
      (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> norm_num
""", fwd=r"""
let alpha := fun i j a => decide (x.assignedStaff i = a ∧ x.assignedStaff j = a ∧ x.precedes i j)
let beta := fun i j a => decide (x.assignedRoom i = a ∧ x.assignedRoom j = a ∧ x.precedes i j)
""",rules=_BIT+",idle,transitiveRow,Finset.sum_ite_eq,Finset.mem_univ,if_true",
            special=r"""
try
  solve | repeat' first | apply And.intro | exact hx | assumption | refine ⟨alpha,beta,?_⟩
""",value="simp only [gold,WholeReference.model,submitted,WholeReference.bit,Nat.cast_succ] <;> rfl",
            imports=("Mathlib.Tactic.NormNum",))
    if pid == "P0183":
        return lift(public="feasible supplierOk shipping weight emptyWeight days bit",
            lemmas=_BITS+r"""
have dayCount (n : ℕ) : (↑(2*(n+1)) : ℝ) = 2*((n:ℝ)+1) := by norm_cast
""", rules=_BIT+",dayCount,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Finset.sum_add_distrib,mul_assoc",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.objective,WholeReference.days,
  WholeReference.weight,WholeReference.emptyWeight,WholeReference.bit,dayCount,
  Nat.cast_add,Nat.cast_mul,Nat.cast_one,Finset.mul_sum,mul_assoc,add_assoc] <;> rfl
""")
    if pid == "P0184":
        return lift(public="feasible production installed incomingStock capital logistics previous allowed bit",
            lemmas=_SUMS+_GUARDS, rules=_GUARD+",Finset.sum_filter,Finset.sum_sub_distrib,ite_and,Fin.val_inj",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.seasonal,WholeReference.bit,
  Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
first
| rfl
| congr 1 <;> first | exact block4 _ | exact cycle3 _ | exact Finset.sum_comm | rfl
""")
    if pid == "P0189":
        return lift(public="routeOk airArc depot terminal served bit",lemmas=_SUMS+_BITS+_GUARDS,
            rules=_BIT+","+_GUARD+",Finset.sum_filter,Finset.sum_add_distrib,ite_and",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.bit,Finset.mul_sum,
  Finset.sum_add_distrib,mul_add,mul_assoc,add_assoc]
apply Finset.sum_congr rfl
intro k _
first | rfl | congr 1 <;> first | exact cycle3 _ | exact Finset.sum_comm | rfl
""")
    if pid == "P0191":
        return lift(public="feasible orderAt intervalOk visits atPlace jobs bit",
            lemmas=_BITS+r"""
have place {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, if j = i then (1 : ℝ) else 0) = 1 := by simp
have position {n : ℕ} (a b : Fin n) : a = b ↔ a.val = b.val := Fin.ext_iff
""", rules=_BIT+",place,position,Fin.val_succ,Fin.val_castSucc,Finset.sum_ite_eq,Finset.mem_univ,if_true")
    if pid == "P0193":
        return lift(public="feasible routeOk canFinish",lemmas=r"""
have visits {n : ℕ} (r : List (Fin n)) (a : Fin n) :
    (∑ i : Fin r.length, if r.get i = a then (1:ℕ) else 0) = r.count a := by
  induction r with
  | nil => simp
  | cons j r ih =>
    rw [Fin.sum_univ_succ,List.count_cons]
    by_cases h : j = a <;> simp [h,ih,Nat.add_comm,Ne.symm]
""",rules="visits,List.length_pos,List.nodup_iff_count_le_one,Finset.sum_filter",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.objective,List.length_pos]
congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
  simp [WholeReference.costAlong,Fin.sum_univ_succ,add_assoc]
""")
    if pid == "P0199":
        return lift(public="responseOk arrivalBound transferCount responseCost bit", lemmas=_GUARDS+r"""
have noTransfer {α : Type} [DecidableEq α] [Fintype α] (z : α) (f : α → ℝ) :
    (∑ j, if j = z then 0 else f j) = ∑ j, if j ≠ z then f j else 0 := by simp [ite_not]
""",rules=_GUARD+",noTransfer,Finset.sum_filter,Finset.sum_add_distrib,mul_assoc",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.bit,WholeReference.responseCost,
  WholeReference.transferCount,noTransfer,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,add_assoc]
congr 1
apply Finset.sum_congr rfl
intro s _
first | rfl | congr 1 <;> first | exact Finset.sum_comm | rfl
""")
    if pid == "P0202":
        return lift(public="feasible yardRows cranes present finish start",lemmas=r"""
have occupancy (a b t : ℕ) : (a+1 ≤ t+1 ∧ t+1 ≤ a+b) ↔ a ≤ t ∧ t < a+b := by omega
""",rules="occupancy,decide_eq_true_eq,Fin.val_succ,Nat.cast_add,Nat.cast_one,ite_and",
            value=r"""
simp only [gold,WholeReference.model,submitted,WholeReference.cost,WholeReference.finish,
  WholeReference.start,Nat.cast_add,Nat.cast_one,Finset.mul_sum,mul_assoc,add_assoc] <;> rfl
""")
    if pid == "P0204":
        return lift(public="feasible portOk responseOk arrival craneHours cranes shoreHour companyCost ownerBill bit",
            lemmas=_GUARDS+_BITS+r"""
have lateness (a b : ℝ) : max 0 (a-b) = if b ≤ a then a-b else 0 := by
  by_cases h : b ≤ a
  · rw [if_pos h,max_eq_right (sub_nonneg.mpr h)]
  · rw [if_neg h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
""",rules=_GUARD+","+_BIT+",lateness,Finset.sum_filter,Finset.mul_sum,Nat.cast_add,Nat.cast_one",
            value="simp only [gold,WholeReference.model,submitted,WholeReference.bit,max_comm,lateness] <;> rfl")
    if pid == "P0206":
        return lift(public="berthOk resources cargo operation siteWork handled backlog required present bit",
            lemmas=_GUARDS+r"""
have segment (i j n : ℕ) :
    (i ≤ j ∧ j < i+n) ↔ ∃ q : Fin n, i+q.val = j := by
  constructor
  · rintro ⟨u,v⟩
    exact ⟨⟨j-i, by omega⟩, by simp; omega⟩
  · rintro ⟨q,h⟩
    omega
""",rules=_GUARD+",segment,decide_eq_true_eq,Fin.val_succ,Finset.sum_filter,ite_and",
            value="simp only [gold,WholeReference.model,submitted,Nat.cast_add,Nat.cast_ofNat] <;> rfl")
    return (), "", ""
