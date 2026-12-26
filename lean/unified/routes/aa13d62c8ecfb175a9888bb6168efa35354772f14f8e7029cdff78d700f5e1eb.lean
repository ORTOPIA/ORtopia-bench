import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Nodup
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Data.List.Nodup
open WholeReference
namespace Late80
abbrev p : GParam := ⟨1,1,2,1,1,fun _ => 1,fun _ => 1⟩
def data : GInput p where
  probability := fun _ => 1
  advanceCost := fun _ => 0
  liveCost := fun _ _ => 1
  shortageCost := fun _ => 1
  required := fun _ => 1
  baseAirport := fun _ => 0
  startAirport := fun _ _ => 0
  ready := fun _ _ => 2
  horizon := fun _ => 1
  copyOf := fun _ _ => 0
  origin := fun _ => 0
  dest := fun _ => 1
  scheduled := fun _ => 0
  departure := fun _ _ => 0
  arrival := fun _ _ => 1
  compatible := fun _ _ _ => false
  turn := fun _ _ _ _ => 0
  swapCost := fun _ _ => 0
  delayCost := fun _ _ => 0
  departureInSlot := fun _ _ _ => true
  arrivalInSlot := fun _ _ _ => false
  capacity := fun _ _ => 1

def ground (idle : Bool) : GPlan p where
  advanceCancel := fun _ => true
  liveCancel := fun _ _ => false
  route := fun _ _ => if idle then some [] else none
  shortage := fun _ _ => if idle then 0 else 1

theorem admitted : (gold p).accepts data := by
  refine ⟨fun _ => zero_lt_one,?_,fun _ _ => zero_lt_one,fun _ => zero_le_one,
     fun _ _ => ⟨le_rfl,zero_le_one⟩,fun _ _ _ _ => le_rfl⟩
  simp [data,p,S,Fin.sum_univ_one]

theorem flyNone : (gold p).feasible data (ground false) := by
  refine ⟨fun _ _ _ h => (by cases h),?_,?_,?_⟩
  · intro s f
    change (∑ a : Fin 1, (([].count f : Nat) : Int)) + 1 + 0 = 1
    simp
  · intro s o
    change (∑ a : Fin 1, (0 : Int)) ≤ 1
    simp
  · intro s b
    change (1 : Int) ≤ (∑ a : Fin 1, (0 : Int)) + 1
    simp

theorem idle : (submitted p).feasible data (ground true) := by
  simp only [submitted]
  norm_num [p,data,ground,Option.elim,Fin.sum_univ_one]
  intro _
  exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem goldLower (x : GPlan p) (h : (gold p).feasible data x) :
    1 ≤ (gold p).value data x := by
  have noRoute : x.route = fun _ _ => none := by
    funext s a
    cases eq : x.route s a with
    | none => rfl
    | some cs =>
      have hc := (h.1 s a cs eq).2
      cases cs with
      | nil =>
        change (2 : ℝ) ≤ 1 at hc
        norm_num at hc
      | cons c cs =>
        have bad : false = true := hc.1
        cases bad
  cases x with
  | mk adv live routes short =>
    dsimp only at noRoute
    subst routes
    have bound := h.2.2.2 0 0
    change (1 : Int) ≤ (∑ a : Fin 1, (0 : Int)) + (short 0 0 : Int) at bound
    simp only [Finset.sum_const_zero,zero_add] at bound
    have b : (1 : ℝ) ≤ (short 0 0 : ℝ) := by exact_mod_cast bound
    simp only [gold,model]
    simp only [S,L,B,A,p,Fin.sum_univ_one]
    change (1 : ℝ) ≤ 0*((show Int from if adv 0 then 1 else 0) : ℝ) +
      1*(1*((show Int from if live 0 0 then 1 else 0):ℝ) + 0 + 1*(short 0 0:ℝ))
    split_ifs <;> norm_num <;> linarith

theorem zeroLower (x : GPlan p) : 0 ≤ (submitted p).value data x := by
  simp only [submitted]
  simp only [p,Fin.sum_univ_one]
  cases h : x.route 0 0 <;> simp [data,Option.elim,h] <;> split_ifs <;> positivity

theorem goldAttain : (gold p).value data (ground false) = 1 := by
  simp only [gold,model,S,L,B,A,p,Fin.sum_univ_one]
  change (0 : ℝ)*((1:Int):ℝ) + 1*(1*((0:Int):ℝ) + 0 + 1*((1:Nat):ℝ)) = 1
  norm_num

theorem subAttain : (submitted p).value data (ground true) = 0 := by
  simp only [submitted]
  norm_num [ground,data,p,Option.elim,Fin.sum_univ_one]
end Late80
open Late80
theorem unavailableGap :
    (gold p).accepts data ∧ data.horizon 0 < data.ready 0 0 ∧
    (gold p).sense = .min ∧ (submitted p).sense = .min ∧
    (∃ x, (gold p).feasible data x ∧ (gold p).value data x = 1) ∧
    (∀ x, (gold p).feasible data x → 1 ≤ (gold p).value data x) ∧
    (∃ x, (submitted p).feasible data x ∧ (submitted p).value data x = 0) ∧
    (∀ x, (submitted p).feasible data x → 0 ≤ (submitted p).value data x) :=
  ⟨admitted,by norm_num [data],rfl,rfl,⟨ground false,flyNone,goldAttain⟩,goldLower,
    ⟨ground true,idle,subAttain⟩,fun x _ => zeroLower x⟩
open WholeReference
namespace FlightCosts
private theorem sumIndex {X : Type} (f : X → ℝ) (cs : List X) :
    (cs.map f).sum = ∑ i : Fin cs.length, f (cs.get i) := by
  induction cs with
  | nil => simp
  | cons j rest ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change _ = ∑ i : Fin (rest.length + 1), f ((j :: rest).get i)
    rw [Fin.sum_univ_succ]
    rfl
private theorem optSum {X : Type} (f : X → ℝ) (r : Option (List X)) :
    ((r.getD []).map f).sum = r.elim 0 (fun cs => ∑ i : Fin cs.length, f (cs.get i)) := by
  cases r with
  | none => rfl
  | some cs => exact sumIndex f cs
private theorem intBit (b : Bool) :
    ((show Int from if b then 1 else 0) : ℝ) = if b then 1 else 0 := by
  cases b <;> norm_num
end FlightCosts

theorem sameAirCost (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,WholeReference.model,submitted]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro l _
    exact congrArg (d.advanceCost l * ·) (FlightCosts.intBit (x.advanceCancel l))
  · apply Finset.sum_congr rfl
    intro s _
    apply congrArg (d.probability s * ·)
    apply congrArg₂ (· + ·) _ rfl
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro l _
      exact congrArg (d.liveCost s l * ·) (FlightCosts.intBit (x.liveCancel s l))
    · apply Finset.sum_congr rfl
      intro a _
      exact FlightCosts.optSum (fun c => d.swapCost a (d.copyOf s c) + d.delayCost s c) (x.route s a)


namespace FlightBridge
open private WholeReference.chain WholeReference.atBase WholeReference.bit WholeReference.selected WholeReference.uses from WholeReference
open WholeReference
variable {p : GParam}
theorem uniqueLegs {X Y : Type} (f : X → Y) (cs : List X) :
    (cs.map f).Nodup ↔ (∀ i j : Fin cs.length, i ≠ j → f (cs.get i) ≠ f (cs.get j)) := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij he
    let ii : Fin (cs.map f).length := ⟨i,by simp⟩
    let jj : Fin (cs.map f).length := ⟨j,by simp⟩
    have k : ii = jj := h (by simpa only [List.get_map] using he)
    have kx := congrArg Fin.val k; exact hij (Fin.ext kx)
  · intro h i j e
    simp only [List.get_map] at e
    by_contra n
    exact h _ _ (fun eq => by have z := congrArg Fin.val eq; exact n (Fin.ext z)) e

theorem countLeg {X Y : Type} [DecidableEq Y] (f : X → Y) (y : Y) (r : Option (List X)) :
    (((((r.getD []).map f).count y : Int)) : ℝ) =
      r.elim 0 (fun cs => ∑ i : Fin cs.length, if f (cs.get i) = y then (1 : ℝ) else 0) := by
  cases r with
  | none => simp [Option.elim]
  | some cs =>
    change ((((cs.map f).count y : Int)) : ℝ) = ∑ i : Fin cs.length, if f (cs.get i) = y then (1 : ℝ) else 0
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.count_cons,List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,List.get_cons_succ]
      simp only [Int.cast_natCast] at ih
      simp [ih,eq_comm,add_comm]

theorem useSlots {X : Type} (f g : X → Bool) (r : Option (List X)) :
    ((((r.getD []).map (fun c => WholeReference.bit (f c) + WholeReference.bit (g c))).sum) : ℝ) =
      r.elim 0 (fun cs => ∑ i : Fin cs.length,
        ((if f (cs.get i) then (1 : ℝ) else 0) + (if g (cs.get i) then 1 else 0))) := by
  cases r with
  | none => simp [Option.elim]
  | some cs =>
    simp only [Option.elim,Option.getD]
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,Int.cast_add,ih,List.length_cons,Fin.sum_univ_succ,
        List.get_cons_zero,List.get_cons_succ,FlightCosts.intBit]
      apply congrArg₂ (· + ·)
      · exact congrArg₂ (· + ·) (FlightCosts.intBit (f c)) (FlightCosts.intBit (g c))
      rfl

theorem lastLoc {X Y : Type} [DecidableEq Y] (f : X → Y) (b z : Y) (cs : List X) :
    (if cs.foldl (fun _ c => f c) z = b then (1 : ℝ) else 0) =
      (if cs.length = 0 then (if z = b then (1 : ℝ) else 0) else
        ∑ i : Fin cs.length, if i.val + 1 = cs.length ∧ f (cs.get i) = b then (1 : ℝ) else 0) := by
  induction cs generalizing z with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,List.get_cons_succ,Fin.val_zero,
      Fin.val_succ,Nat.succ.injEq,Nat.add_eq_zero,one_ne_zero,and_false,if_false]
    cases cs with
    | nil => simp
    | cons a cs => simp

theorem endBase (d : GInput p) (s : S p) (a : A p) (b : B p) (x : GPlan p) :
    (WholeReference.atBase d s a b x : ℝ) = (x.route s a).elim 0 (fun cs =>
    if cs.length = 0 then (if d.startAirport s a = d.baseAirport b then (1 : ℝ) else 0) else
    ∑ i : Fin cs.length, if i.val + 1 = cs.length ∧ d.dest (d.copyOf s (cs.get i)) = d.baseAirport b
      then (1 : ℝ) else 0) := by
  unfold WholeReference.atBase
  cases x.route s a with
  | none => simp [Option.elim]
  | some cs =>
    simp only [Int.cast_ite,Int.cast_one,Int.cast_zero,Option.elim]
    exact lastLoc (fun c => d.dest (d.copyOf s c)) (d.baseAirport b) (d.startAirport s a) cs







theorem chainGraph (d : GInput p) (s : S p) (a : A p) (z : E p) (t : ℝ) (l : Option (L p))
    (cs : List (Copy s)) :
    WholeReference.chain d s a z t l cs ↔
    (∀ i : Fin cs.length, d.compatible s a (cs.get i) = true) ∧
    (∀ i : Fin cs.length, i.val = 0 → d.origin (d.copyOf s (cs.get i)) = z ∧
     t + l.elim 0 (fun last => d.turn s a last (d.copyOf s (cs.get i))) ≤ d.departure s (cs.get i)) ∧
    (∀ i : Fin cs.length, i.val + 1 = cs.length → d.arrival s (cs.get i) ≤ d.horizon s) ∧
    (∀ i j : Fin cs.length, i.val + 1 = j.val →
       d.dest (d.copyOf s (cs.get i)) = d.origin (d.copyOf s (cs.get j)) ∧
       d.arrival s (cs.get i) + d.turn s a (d.copyOf s (cs.get i)) (d.copyOf s (cs.get j)) ≤
       d.departure s (cs.get j)) ∧ (cs = [] → t ≤ d.horizon s) := by
  induction cs generalizing z t l with
  | nil =>
    change (t ≤ d.horizon s) ↔ _
    exact ⟨fun h => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun _ => h⟩,fun h => h.2.2.2.2 rfl⟩
  | cons c cs ih =>
    change (d.compatible s a c = true ∧ d.origin (d.copyOf s c) = z ∧
      t + l.elim 0 (fun last => d.turn s a last (d.copyOf s c)) ≤ d.departure s c ∧
      WholeReference.chain d s a (d.dest (d.copyOf s c)) (d.arrival s c) (some (d.copyOf s c)) cs) ↔ _
    rw [ih]
    simp only [List.length_cons,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,List.get_cons_zero,
      List.get_cons_succ, Nat.succ.injEq, Nat.succ_ne_zero,false_implies,forall_const,
      true_implies,List.cons_ne_nil,Option.elim,and_true,true_and,Nat.add_one_ne_zero]
    simp only [eq_comm (a := 0),List.length_eq_zero,eq_comm (a := d.dest (d.copyOf s c))]
    tauto


theorem sameFlights (d : GInput p) (x : GPlan p) (ready : ∀ s a, x.route s a = some [] → d.ready s a ≤ d.horizon s) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,WholeReference.model,submitted]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · apply forall_congr'
    intro s
    apply forall_congr'
    intro a
    specialize ready s a
    cases e : x.route s a with
    | none => simp [Option.elim]
    | some cs =>
      simp only [Option.elim, Option.some.injEq, forall_eq']
      have j : cs = [] → d.ready s a ≤ d.horizon s := fun h => ready (h ▸ e)
      rw [uniqueLegs,chainGraph]
      simp only [Option.elim,add_zero, j,and_true,ge_iff_le]
      tauto
  · apply forall_congr'
    intro s
    apply forall_congr'
    intro l
    have castz (k l : Int) : k = l ↔ (k:ℝ) = (l:ℝ) := Int.cast_inj.symm
    rw [castz]
    simp only [Int.cast_add,Int.cast_sum,Int.cast_one,WholeReference.selected,countLeg,
      WholeReference.bit,Int.cast_ite,Int.cast_zero,add_assoc,add_comm,add_left_comm]
  · apply forall_congr'
    intro s
    apply forall_congr'
    intro o
    rw [← Int.cast_le (R := ℝ)]
    simp only [Int.cast_sum,WholeReference.selected]
    have hu (a : A p) : (((((x.route s a).getD []).map (WholeReference.uses d s o)).sum) : ℝ) = _ := useSlots (d.departureInSlot s o) (d.arrivalInSlot s o) (x.route s a)
    simp only [hu]
  · apply forall_congr'
    intro s
    apply forall_congr'
    intro b
    rw [← Int.cast_le (R := ℝ)]
    simp only [Int.cast_sum,Int.cast_natCast,Int.cast_add,endBase,ge_iff_le]

theorem characterize (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x ∧
      (∀ s a, x.route s a = some [] → d.ready s a ≤ d.horizon s) := by
  constructor
  · intro g
    have r : ∀ s a, x.route s a = some [] → d.ready s a ≤ d.horizon s :=
      fun s a eq => (g.1 s a [] eq).2
    exact ⟨(sameFlights d x r).mp g,r⟩
  · exact fun ⟨h,r⟩ => (sameFlights d x r).mpr h
def extended (p : GParam) : GParam := {p with airports:=p.airports+1}
variable (d : GInput p)
def enc : GInput (extended p) where
  probability := d.probability
  advanceCost := d.advanceCost
  liveCost := d.liveCost
  shortageCost := d.shortageCost
  required := d.required
  baseAirport := fun b => (d.baseAirport b).castSucc
  startAirport := fun s a => if d.ready s a ≤ d.horizon s then (d.startAirport s a).castSucc else Fin.last p.airports
  ready := fun s a => min (d.ready s a) (d.horizon s)
  horizon := d.horizon
  copyOf := d.copyOf
  origin := fun f => (d.origin f).castSucc
  dest := fun f => (d.dest f).castSucc
  scheduled := d.scheduled
  departure := d.departure
  arrival := d.arrival
  compatible := d.compatible
  turn := d.turn
  swapCost := d.swapCost
  delayCost := d.delayCost
  departureInSlot := d.departureInSlot
  arrivalInSlot := d.arrivalInSlot
  capacity := d.capacity
def up (x : GPlan p) : GPlan (extended p) := ⟨x.advanceCancel,x.liveCancel,x.route,x.shortage⟩
def down (x : GPlan (extended p)) : GPlan p :=
  ⟨x.advanceCancel,x.liveCancel,fun s a => if d.ready s a ≤ d.horizon s then x.route s a else none,x.shortage⟩
theorem castNe (i : E p) : i.castSucc ≠ Fin.last p.airports :=
  fun h => i.isLt.ne (congrArg Fin.val h)
theorem castChain (s : S p) (a : A p) (o : E p) (t : ℝ) (g : Option (L p)) (l : List (Copy s)) :
   WholeReference.chain (enc d) s a o.castSucc t g l ↔ WholeReference.chain d s a o t g l := by
  induction l generalizing o t g with
  | nil => rfl
  | cons c l ih =>
    rw [WholeReference.chain,WholeReference.chain]
    dsimp only [enc]
    rw [Fin.castSucc_inj]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _)))
theorem chrono (hd : (gold p).accepts d) (s : S p) (a : A p) (o : E p) (t : ℝ) (g : Option (L p))
    (l : List (Copy s)) (h : WholeReference.chain d s a o t g l) : t≤d.horizon s := by
  induction l generalizing o t g with
  | nil => exact h
  | cons c l ih =>
    rw [WholeReference.chain] at h
    have m := ih _ _ _ h.2.2.2
    have n : 0≤g.elim 0 (fun last => d.turn s a last (d.copyOf s c)) := by
      cases g with
      | none => exact le_rfl
      | some f => exact hd.2.2.2.2.2 s a f _
    exact (le_add_of_nonneg_right n).trans (h.2.2.1.trans ((hd.2.2.2.2.1 s c).2.trans m))
theorem recov (hd : (gold p).accepts d) (x : GPlan p) (hx : (gold p).feasible d x) :
    down d (up x) = x := by
  have e : (down d (up x)).route = x.route := by
    funext s a
    dsimp only [down,up]
    split
    · rfl
    · rename_i h
      cases he : x.route s a with
      | none => rfl
      | some cs => exact False.elim (h (chrono d hd s a _ _ _ cs (hx.1 s a cs he).2))
  exact congrArg (fun r => Plan.mk x.advanceCancel x.liveCancel r x.shortage) e
theorem stay (s : S p) (a : A p) (b : B p) (x : GPlan p) (h : d.ready s a ≤ d.horizon s) :
  WholeReference.atBase (enc d) s a b (up x) = WholeReference.atBase d s a b x := by
  apply (Int.cast_inj (α:=ℝ)).mp
  rw [endBase,endBase]
  simp only [enc,up,if_pos h,Fin.castSucc_inj]
  rfl
theorem padUp (hd : (gold p).accepts d) (x : GPlan p) (hx : (gold p).feasible d x) :
   (gold (extended p)).feasible (enc d) (up x) := by
  refine ⟨?_,hx.2.1,hx.2.2.1,?_⟩
  · intro s a l hl
    obtain ⟨a1,a2⟩ := hx.1 s a l hl
    have e := chrono d hd s a _ _ _ l a2
    refine ⟨a1,?_⟩
    dsimp only [enc]
    rw [if_pos e,min_eq_left e]
    exact (castChain d s a _ _ _ l).mpr a2
  · intro s b
    have e : ∀ a,WholeReference.atBase (enc d) s a b (up x) = WholeReference.atBase d s a b x := by
      intro a
      by_cases u : d.ready s a ≤ d.horizon s
      · exact stay d s a b x u
      · cases he : x.route s a with
        | none => simp [WholeReference.atBase,up,he]
        | some l => exact False.elim (u (chrono d hd s a _ _ _ l (hx.1 s a l he).2))
    simp_rw [e]
    exact hx.2.2.2 s b
theorem unavailable (x : GPlan (extended p)) (hx : (gold (extended p)).feasible (enc d) x)
   (s : S p) (a : A p) (h : ¬d.ready s a ≤ d.horizon s) :
    x.route s a = none ∨ x.route s a = some [] := by
  cases he : x.route s a with
  | none => exact Or.inl rfl
  | some l =>
    cases l with
    | nil => exact Or.inr rfl
    | cons c l =>
      have e := (hx.1 s a _ he).2
      rw [WholeReference.chain] at e
      have r := e.2.1
      dsimp only [enc] at r
      rw [if_neg h] at r
      exact False.elim (castNe _ r)
theorem selectedSame (x : GPlan (extended p)) (hx : (gold (extended p)).feasible (enc d) x)
   (s : S p) (a : A p) : WholeReference.selected (down d x) s a = WholeReference.selected x s a := by
  unfold WholeReference.selected
  dsimp only [down]
  split
  · rfl
  · rename_i h
    rcases unavailable d x hx s a h with e|e <;> rw [e] <;> rfl
theorem padDown (x : GPlan (extended p)) (hx : (gold (extended p)).feasible (enc d) x) :
    (gold p).feasible d (down d x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s a l hl
    dsimp only [down] at hl
    split at hl
    · rename_i e
      obtain ⟨a1,a2⟩ := hx.1 s a l hl
      dsimp only [enc] at a2
      rw [if_pos e,min_eq_left e] at a2
      exact ⟨a1,(castChain d s a _ _ _ l).mp a2⟩
    · contradiction
  · intro s f;simp_rw [selectedSame d x hx];exact hx.2.1 s f
  · intro s o;simp_rw [selectedSame d x hx];exact hx.2.2.1 s o
  · intro s b
    have e : ∀ a, WholeReference.atBase d s a b (down d x) = WholeReference.atBase (enc d) s a b x := by
      intro a
      by_cases u : d.ready s a ≤ d.horizon s
      · apply (Int.cast_inj (α:=ℝ)).mp
        rw [endBase,endBase]
        simp only [down,enc,if_pos u,Fin.castSucc_inj]
        rfl
      · rcases unavailable d x hx s a u with r|r <;> simp [WholeReference.atBase,down,enc,u,r,Ne.symm (castNe (d.baseAirport b))]
    simp_rw [e];exact hx.2.2.2 s b
def converted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan (extended p)
  feasible := fun d => (submitted (extended p)).feasible (enc d)
  accepts := fun d => (gold (extended p)).accepts (enc d) ∧ ∀ s a,(enc d).ready s a ≤ (enc d).horizon s
  observe := down
  value := fun d => (submitted (extended p)).value (enc d)
  sense := .min
theorem ready (hd : (gold p).accepts d) : (converted p).accepts d := ⟨hd,fun s a => min_le_right _ _⟩
theorem universal : ∀ p,PlanGraph.Equivalent (gold p) (converted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    have h := padUp d hd x hx
    exact ⟨up x,((characterize _ _).mp h).1,recov d hd x hx,(sameAirCost _ (enc d) (up x)).symm⟩
  · intro d hd x hx
    have h := (sameFlights (enc d) x (fun s a _ => (ready d hd).2 s a)).mpr hx
    refine ⟨down d x,padDown d x h,rfl,?_⟩
    change (gold p).value d (down d x) = (submitted (extended p)).value (enc d) x
    rw [← sameAirCost]
    dsimp only [gold,WholeReference.model]
    simp_rw [selectedSame d x h]
    rfl
end FlightBridge

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ ∀ s a, d.ready s a ≤ d.horizon s}
    (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨x,((FlightBridge.characterize d x).mp hx).1,rfl,(sameAirCost p d x).symm⟩
  · intro d h x hx
    exact ⟨x,(FlightBridge.sameFlights d x (fun s a _ => h.2 s a)).mpr hx,rfl,sameAirCost p d x⟩
end
#print axioms unavailableGap
#print axioms sameAirCost
#print axioms FlightBridge.characterize
#print axioms effective


#print axioms FlightBridge.ready
#print axioms FlightBridge.universal

#check unavailableGap
#check sameAirCost
#check FlightBridge.characterize
#check effective
#check FlightBridge.ready
#check FlightBridge.universal
