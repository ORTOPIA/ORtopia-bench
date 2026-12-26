"""Explicit witnesses for alternate encodings of the same public plan.

The generated Lean terms are guesses for existential witnesses. No properties
of a witness are assumed. The two full transfers still have to type check.
"""
from .early187_direct import lift, _BITS, _BIT, _GUARD, _GUARDS, _SUMS


def _tuple(*xs):
    return "(" + ", ".join(xs) + ")"


def _projections(n):
    return ["x" + ".2" * k + (".1" if k < n - 1 else "") for k in range(n)]


def _record(*xs):
    return "⟨" + ", ".join(xs) + "⟩"


def _cost(terms="", rules=""):
    defs = "gold,WholeReference.model,submitted"
    if terms:
        defs += "," + ",".join("WholeReference." + term for term in terms.split())
    if rules:
        defs += "," + rules
    return f"first | rfl | (simp only [{defs}] <;> rfl)"


def alternatives(pid):
    if pid == "P0041":
        # f14 asks for eight disaggregated entering/leaving sums. The
        # truck, drone-only, eligible and joint totals are separate.
        return lift(private="arc depot finish energyM road air truck drone flight outgoing incoming eligibleIn eligibleOut within hoverProduct bit",
            fw=_tuple("x","maximum","(fun k j => ∑ i, road k i j)","(fun k i => ∑ j, road k i j)",
                "(fun k j => ∑ i, fly k i j)","(fun k i => ∑ j, fly k i j)",
                "(fun k j => ∑ i, if d.eligible i then fly k (.inr i) j else 0)",
                "(fun k i => ∑ j, if d.eligible j then fly k i (.inr j) else 0)",
                "(fun k j => ∑ i, joint k i j)","(fun k i => ∑ j, joint k i j)"),
            bw="x.1", fwd=r"""
let joint := fun k i j => if x.together k i j then (1:ℝ) else 0
let fly := fun k i j => if x.fly k i j then (1:ℝ) else 0
let road := fun k i j => joint k i j + (if x.alone k i j then (1:ℝ) else 0)
let full := fun i j => d.factor * (d.tare+d.droneCap) *
    Real.sqrt ((d.horizontal i-d.horizontal j)^2 + (d.vertical i-d.vertical j)^2)
let enabled := fun (i j : WholeReference.N p) => i ≠ .inl true ∧ j ≠ .inl false ∧ i ≠ j
let maximum := Classical.epsilon (fun m : ℝ =>
    (∃ i j, enabled i j ∧ m = full i j) ∧ ∀ i j, enabled i j → full i j ≤ m)
""", lemmas=_BITS+_GUARDS, rules=_BIT+","+_GUARD+",pow_two,Finset.sum_add_distrib",
            imports=("Mathlib.Data.Real.Sqrt",))
    if pid == "P0059":
        # One path encoding inserts the pre-action inventory. Forget that
        # annotation to get a kernel on event/action histories. The reverse
        # direction still needs to construct the measure and certify its law.
        return lift(private="consumed admissible remaining changed after before history epoch rate totalRate gain rules average",
            fw="(fun n h a => x.policy.probability n " +
               "(fun i => (((h.1 i).1,(h.1 i).2.1),(h.1 i).2.2.2)) (h.2.1,h.2.2.1) a)",
            bw="(⟨policy,law⟩ : WholeReference.Run p)",bwd=r"""
let policy : WholeReference.Plan p := (submitted p).observe d x
let law := Classical.epsilon (fun μ : MeasureTheory.Measure (WholeReference.Path p) =>
    (gold p).feasible d ⟨policy,μ⟩ ∧ (gold p).value d ⟨policy,μ⟩ = (submitted p).value d x)
""", lemmas=r"""
have historyForget (n : ℕ) (h : Fin n → WholeReference.Step p)
    (c : Fin n → WholeReference.Count p) :
    (fun i => (((h i).1.1,(h i).1.2),((c i,(h i).2)).2)) = h := by
  funext i
  rfl
have truncate (ω : WholeReference.Path p) (n : ℕ) (i : Fin n) :
    (fun j : Fin n => ω j.val) i = ω i.val := rfl
""", observation="first | rfl | (simp only [submitted,gold,WholeReference.model,historyForget] <;> rfl)",
            rules="truncate,historyForget,Fin.val_mk,Finset.sum_filter",
            value="first | rfl | (simp only [gold,WholeReference.model,submitted]; ortopia_from hx)")
    if pid == "P0069":
        return lift(private="bit before",public="feasible",fw="(x.toPlan,x.fee)",bw="⟨x.1,x.2⟩",
            lemmas=_BITS+r"""
have duration (j s n : ℕ) :
    (s + 1 + n > j + 1 ∧ s + 1 ≤ j + 1) ↔ s ≤ j ∧ j < s+n := by omega
have startFee (h j k : ℕ) :
    (h+1+k ≥ j+1 ∧ h+1 < j+1) ↔ h < j ∧ j ≤ h+k := by omega
have cut (j : Fin p.periods) (f : ℕ → Prop) :
    (∀ k : ℕ, 1 ≤ k → k ≤ j.val → f k) ↔
    (∀ k : Fin p.periods, 1 ≤ k.val → k.val < j.val+1 → f k.val) := by
  constructor
  · exact fun h k ha hb => h k.val ha (by omega)
  · exact fun h k ha hb => h ⟨k,by omega⟩ ha (by simp; omega)
""", rules=_BIT+",duration,startFee,cut,Nat.add_le_add_iff_right,Nat.add_lt_add_iff_right",
            value=_cost(rules="toReal"))
    if pid == "P0075":
        return lift(private="nbit bit common pair disjointTime relaxation",
            fw="(x.toPlan,x.used,x.order,(fun i => x.start i + x.length i),x.makespan)",
            bw="⟨(submitted p).observe d x,x.2.1,x.2.2.1,x.2.2.2.2⟩",
            lemmas=_BITS+r"""
have masked (a b : Bool) :
    (if (a && b) then (1:ℝ) else 0) = if a then (if b then 1 else 0) else 0 := by
  cases a <;> cases b <;> rfl
""",rules=_BIT+",masked,Bool.and_eq_true,Nat.cast_sum,Finset.sum_filter,sub_le_iff_le_add",
            observation=r"""first
| rfl
| have supported := hx.1.1
  simp only [gold,WholeReference.model,submitted]
  congr 1
  funext i g r
  cases hb : x.choice i g r <;> simp [hb, supported]""")
    if pid == "P0081":
        return lift(private="served maxDeadline bit",fw="(x,peak d)",bw="x.1",
            lemmas=_BITS+_GUARDS+r"""
let peak := fun d : GInput p => Classical.epsilon (fun v : ℝ =>
   (∃ i, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v)
have bound (d : GInput p) (hd : (gold p).accepts d) :
    (∃ i, peak d = d.deadline i) ∧ ∀ i, d.deadline i ≤ peak d := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d.deadline
    ⟨⟨0,hd.1⟩,Finset.mem_univ _⟩
  exact Classical.epsilon_spec (p:=fun v : ℝ => (∃ j, v = d.deadline j) ∧ ∀ j, d.deadline j ≤ v)
    ⟨d.deadline i,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _)⟩
""", fwd="have top := bound d hd", bwd=r"""
have uniq : x.2 = peak d := by
  obtain ⟨⟨j,hj⟩,le⟩ := bound d hd
  obtain ⟨i,hi⟩ := hx.1.2
  exact le_antisymm (by rw [hi]; exact le i) (by rw [hj]; exact hx.1.1 j)
""", normal="try simp only [uniq] at hx\ntry simp only [top.1, top.2] at hx ⊢",
            rules=_BIT+","+_GUARD+",Finset.sum_add_distrib,mul_assoc,add_assoc",
            value=_cost(rules="Finset.mul_sum,Finset.sum_mul,add_assoc,mul_assoc"))
    if pid == "P0123":
        return lift(public="timetableOk responseOk departs available stock directModules modules clock bit",
            fw="(x,level)",bw="x.1",fwd=r"""
let level := fun w (v : WholeReference.Station p) (t : ℕ) =>
    if t = 0 then (d.inventory v : ℝ) else
    ∑ u : WholeReference.Station p, ∑ j : WholeReference.Minute p,
      if u.val + 1 = v.val ∧ j.val + 1 = t then (WholeReference.stock d x w u v j : ℝ) else 0
""", lemmas=_GUARDS+r"""
have cumulative (a b t : ℕ) (z : ℝ) :
    (if a+b ≤ t+1 then z else 0) =
    (if a+b ≤ t then z else 0) + (if a+b = t+1 then z else 0) := by
  split_ifs <;> first | simp | omega
""", rules=_GUARD+",Int.cast_sum,Int.cast_add,Int.cast_sub,Finset.sum_add_distrib,Fin.val_inj",
            value=_cost("cost passengerCost clock modules bit","Finset.mul_sum,mul_assoc,add_assoc"))
    if pid == "P0148":
        # Trip false/true encode initial/service bands, link false/true
        # encode charging/deadheading. The public operational plan is shared.
        return lift(public="feasible linkOk tripOk bandOk outgoing incoming bit",
            fw=_tuple("(fun w k => (x w k).toOperations)",
                "(fun w k i b h => let q := if b then (x w k).serviceBand i else (x w k).startBand i; (q.amount h,q.enabled h))",
                "(fun w k l b h => let q := if b then (x w k).deadBand l else (x w k).chargeBand l; (q.amount h,q.enabled h))"),
            bw="(fun w k => ⟨x.1 w k,band (x.2.1 w k) true,band (x.2.1 w k) false,"
               "band (x.2.2 w k) true,band (x.2.2 w k) false⟩)",
            bwd=r"""
let band := fun {α : Type} (f : α → Bool → Fin p.bands → ℝ × Bool) (b : Bool) (i : α) =>
  (⟨fun h => (f i b h).1,fun h => (f i b h).2⟩ : WholeReference.BandUse p)
""", lemmas=_BITS+_GUARDS,rules=_BIT+","+_GUARD+",Finset.sum_mul,Finset.mul_sum,Finset.sum_filter",
            value=_cost("bandCost bit","Finset.sum_mul,Finset.mul_sum,mul_assoc,add_assoc"))
    if pid == "P0152":
        arrival,load,order = _projections(4)[1:]
        return lift(public="route electricity consecutive soc energy duration bit",
            fw="(x.toPlan,x.arrSOC,x.load,x.order)",bw=_record("x.1","flag","dep",arrival,"term",load,order),
            bwd=r"""
let arr := x.2.1
let available := fun k i => arr k i + d.rate*x.1.charge k i/d.battery
let term := fun k => available k (Fin.last p.trips)
let dep := fun k (i : WholeReference.Trip p) =>
    if i.val = 0 then d.high else available k ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
let flag := fun k i => decide ((d.high-arr k i)*d.battery/d.rate-x.1.charge k i ≤ 1)
""",lemmas=_BITS+r"""
have charge (a q r b : ℝ) (hb : 0 < b) : (a+r*q/b)*b = a*b+r*q := by
  rw [add_mul,div_mul_cancel₀ _ hb.ne']
""", rules=_BIT+",abs_le,Fin.val_succ,Fin.val_castSucc,Finset.sum_mul,decide_eq_true_eq",
            value=_cost("duration energy bit","Finset.sum_add_distrib,Finset.mul_sum,mul_assoc"))
    if pid == "P0158":
        return lift(public="rail passengerFlow endpoints departure trainsNeeded prior last demandAt transfers continuing ratio beforeAlight share boarding newDemand eligible terminalDemand bit",
            fw="(x.toPlan,queue,riding,ratios,demand)",bw="⟨x.1,queue,riding,origin,destination,terminal⟩",
            fwd=r"""
let queue := fun w a (n : ℕ) s j c =>
    if n = 0 then (0:ℝ) else if h : n-1 < p.trains a then
      x.queue w a ⟨n-1,h⟩ s j c - x.board w a ⟨n-1,h⟩ s j c else 0
let riding := fun w a (n : ℕ) s j =>
    if h : n < p.trains a then x.afterBoard w a ⟨n,h⟩ s j else 0
let ratios := fun w a (n : ℕ) s =>
    if h : n < p.trains a then WholeReference.ratio d x w a ⟨n,h⟩ s else 0
let demand := fun w a (n : ℕ) s j c =>
    if h : n < p.trains a then x.queue w a ⟨n,h⟩ s j c else x.terminalQueue w a s j c
""",bwd=r"""
let queue : WholeReference.Pax p := fun w a k => x.2.2.2.2 w a k.val
let riding : WholeReference.Riders p := fun w a k => x.2.2.1 w a k.val
let terminal := fun w a => x.2.2.2.2 w a (p.trains a)
let origin := fun a k => if x.1.short a k = true ∧
    (d.depot a (d.shortStart a) = true ∨ ∃ b j, x.1.turn b a j k = true) then d.shortStart a else 0
let destination := fun a k => if x.1.short a k = true ∧
    (d.depot a (d.shortEnd a) = true ∨ ∃ b j, x.1.turn a b k j = true) then d.shortEnd a else WholeReference.last p
""",lemmas=_GUARDS+_BITS, rules=_GUARD+","+_BIT+",Fin.val_succ,Fin.val_castSucc,Fin.isLt,Finset.sum_filter",
            value=_cost("score demandAt boarding last bit","Finset.sum_add_distrib,Finset.mul_sum,add_assoc"))
    if pid == "P0159":
        q = _projections(16)
        return lift(public="routeData schemes counts infrastructure budgets sumNewStations enabled conventionalSeats bit",
            fw=_tuple("x.toPlan","bus","routeBus","busCharger","(WholeReference.enabled d x.toPlan)",
                "x.scenario","x.callAt","x.siteUse","x.routePlugs","x.byTime","x.byBus","x.useTime",
                "x.pickBus","x.pickOld","anyBus","station"),
            bw=_record(q[0],*q[5:12],q[13],q[12]),
            fwd=r"""
let bus := fun r b c => decide (0 < x.buses r b c)
let routeBus := fun r b => decide (∃ c, bus r b c = true)
let busCharger := fun b c => decide (∃ r, bus r b c = true)
let anyBus := fun j r c => decide (∃ b, x.siteUse j r b c = true)
let station := fun j c => decide (0 < x.points j c)
""",lemmas=_BITS+_GUARDS, rules=_BIT+","+_GUARD+",decide_eq_true_eq,Finset.sum_filter,Nat.cast_sum,Nat.cast_add",
            value=_cost("sumNewStations bit","Nat.cast_sum,Finset.sum_add_distrib,Finset.mul_sum"))
    if pid == "P0161":
        return lift(public="feasible slotOk ticketOk previous carries parked airborne",
            fw="(x,departure)",bw="x.1",fwd=r"""
let departure := fun n m => (x.flight n m).elim
    ((WholeReference.previous (x.arrival n) 0 m : ℕ) : ℝ) (fun f => (f.depart.val : ℝ))
""",lemmas=r"""
have previousSlot {n : ℕ} (t : Fin n) (f : Fin n → ℕ) :
    (∑ j : Fin n, if j.val+1 = t.val then (f j : ℝ) else 0) =
    if t.val = 0 then 0 else (f ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : ℝ) := by
  by_cases h : t.val = 0
  · simp [h]
  let i : Fin n := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  rw [if_neg h,Finset.sum_eq_single i]
  · rw [if_pos (by dsimp [i]; omega)]
  · intro j _ hj
    exact if_neg (fun he => hj (Fin.ext (by dsimp [i]; omega)))
  · simp
""",rules="previousSlot,Option.elim_none,Option.elim_some,Nat.cast_add,Finset.sum_filter,Fin.val_inj",
            value=_cost(rules="Finset.sum_filter,Finset.mul_sum,Finset.sum_add_distrib"))
    if pid == "P0163":
        return lift(public="tripOk routeOk follows remaining finish origin destination latestDelivery",
            fw="(x,fun g => (WholeReference.latestDelivery d x g : ℝ))",bw="x.1",
            lemmas=r"""
have upper {α : Type} [Fintype α] (f : α → ℕ) (t : ℕ) :
    Finset.univ.sup f ≤ t ↔ ∀ i, f i ≤ t := by simp [Finset.sup_le_iff]
have exactLast {α : Type} [Fintype α] (f : α → ℕ) (t : ℕ)
    (h : ∀ i, f i ≤ t) (m : t = 0 ∨ ∃ i, t = f i) : Finset.univ.sup f = t := by
  refine le_antisymm ((upper f t).mpr h) ?_
  rcases m with rfl|⟨k,rfl⟩
  · exact Nat.zero_le _
  · exact Finset.le_sup (f:=f) (Finset.mem_univ k)
""",rules="upper,Nat.cast_le,Nat.cast_add,Nat.cast_mul,Fin.val_succ,Finset.sum_filter",
            value=_cost("laborTime charging","Nat.cast_sum,Nat.cast_add,Finset.mul_sum,mul_assoc"))
    if pid == "P0165":
        q = _projections(13)
        return lift(public="asset control topology physics powerBalance voltageDrop box bit",
            fw=_tuple("x.investment","(fun s => (x.state s).available)","(fun s => (x.state s).harden)",
                "(fun s l => (x.state s).switch (.inl l))","(fun s => (x.state s).gen)",
                "(fun s => (x.state s).direction)","(fun s _ => (x.state s).cycleEdge)",
                "(fun s => (x.state s).connected)","(fun s => (x.state s).commFlow)",
                "(fun s => (x.state s).generation)","(fun s => (x.state s).served)",
                "(fun s l side k a => if side then -(x.state s).flow l k a else (x.state s).flow l k a)",
                "(fun s => (x.state s).voltage)"),
            bw=_record(q[0],"(fun s => "+_record(q[1]+" s",q[2]+" s",
                "(Sum.elim ("+q[3]+" s) (fun _ => false))",q[4]+" s",
                "(fun l => "+q[1]+" s (.inl l) && !("+q[3]+" s l))",
                "(fun l => decide (∃ c, l ∈ d.cycle c ∧ "+q[6]+" s c l = true))",
                q[5]+" s","(fun l => "+q[11]+" s l false)",q[9]+" s",q[10]+" s",q[12]+" s",
                q[8]+" s",q[7]+" s")+")"),
            lemmas=_GUARDS+_BITS,rules=_GUARD+","+_BIT+",Bool.and_eq_true,decide_eq_true_eq,Finset.sum_filter,neg_neg",
            value=_cost("bit","Finset.sum_add_distrib,Finset.mul_sum,mul_assoc"))
    if pid == "P0172":
        return lift(public="feasible work careCost transitions envelope popBound logCoefficient",
            fw="x.toPlan",bw="⟨x,chooseBand⟩",bwd=r"""
let certificates := fun r i t (a : WholeReference.Bucket p) =>
    let y : WholeReference.Decision p := ⟨x,fun _ _ _ => a⟩
    ∀ b, WholeReference.envelope d y r i t b
let chooseBand := fun r i t => Classical.epsilon (certificates r i t)
""", lemmas=r"""
have localBand {n : ℕ} (a : Fin n) (f : Fin n → Prop)
    (h : ∀ b, a = b → f b) : ∃ b, f b := ⟨a,h a rfl⟩
""",rules="Nat.cast_add,Nat.cast_one,Fin.val_castSucc,Finset.sum_filter,Finset.sum_add_distrib,Finset.mul_sum",
            value=_cost("careCost work","Finset.mul_sum,Finset.sum_add_distrib,mul_assoc,add_assoc"))
    if pid == "P0190":
        return lift(public="signal actionRules gapRules arrival discharge target indicator remainingRed remainingGreen cycle green bit",
            fw="(x.toPlan,x.alpha,x.beta,WholeReference.remainingGreen d x.toPlan,WholeReference.remainingRed d x.toPlan)",
            bw="⟨x.1,x.2.1,x.2.2.1⟩",lemmas=r"""
have changeLane (a : Fin 3) (t : ℝ) :
    t + (if a = 0 then 1 else 0) + (if a = 2 then 1 else 0) =
    t + (if a.val ≠ 1 then 1 else 0) := by
  fin_cases a <;> norm_num
have target (a : WholeReference.Action) (j : ℤ) :
    WholeReference.target j a = j+1-(a.val : ℤ) := by
  fin_cases a <;> norm_num [WholeReference.target] <;> omega
""",rules="target,decide_eq_true_eq,Fin.val_inj,Finset.sum_filter",value=_cost("indicator","changeLane"),
            imports=("Mathlib.Tactic.FinCases","Mathlib.Tactic.NormNum"))
    if pid == "P0208":
        q = _projections(8)
        return lift(public="nodesOK localArc pumpTime envelope dirFlag dirFlow box volume nodeFlow bit",
            fw=_tuple("x.toPlan","x.direction","x.gain","x.drop",
                "(fun e t s n => if h : n < p.extraPoints e t s+2 then x.part e t s ⟨n,h⟩ else 0)",
                "(fun e t s n => if h : n < p.extraPoints e t s+2 then x.segment e t s ⟨n,h⟩ else false)",
                "x.start","x.stop"),
            bw=_record(q[0],q[1],q[6],q[7],q[3],q[2],
                "(fun e t s i => "+q[4]+" e t s i.val)","(fun e t s i => "+q[5]+" e t s i.val)"),
            lemmas=_BITS+r"""
have points {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (if h : i.val < n then f ⟨i.val,h⟩ else 0) = f i := by rw [dif_pos i.isLt]
""", rules=_BIT+",points,Fin.isLt,Fin.eta,Fin.val_succ,Finset.sum_filter,max_comm",
            value=_cost("bit","Finset.sum_add_distrib,Finset.mul_sum"))
    if pid == "P0209":
        # The fast-generator dual surplus need not be recorded. Replace
        # unused values by zero without touching the observable allocation.
        q = _projections(9)
        return lift(public="feasible genOk pricingSupport objective net forGen bit",
            fw=_tuple("x.toPlan","x.capacityDual","x.bidSurplus","x.offerSurplus","x.genSurplus",
                "x.consumerSurplus","x.reserveSurplus","x.facetDual","x.balanceDual"),
            bw=_record(q[0],"(fun g => if d.slow g then "+q[4]+" g else 0)",q[2],q[3],q[1],*q[5:]),
            lemmas=_BITS+_GUARDS+r"""
have priced {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (zone : α → β) (price : β → ℝ) (load : α → ℝ) :
    (∑ z, price z * ∑ c, if zone c = z then load c else 0) = ∑ c, price (zone c)*load c := by
  simp only [Finset.mul_sum,pushed]
  rw [Finset.sum_comm]
  simp
have slow (q : Bool) (t : ℝ) :
    (if q then (if q then t else 0) else 0) = (if q then t else 0) := by cases q <;> rfl
""", rules=_BIT+","+_GUARD+",priced,slow,ite_and,add_assoc,mul_assoc",
            value=_cost("objective bit","add_assoc,mul_assoc"))
    return (), "", ""
