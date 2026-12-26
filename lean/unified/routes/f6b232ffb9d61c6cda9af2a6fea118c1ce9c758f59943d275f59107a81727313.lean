import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open Lean in
macro "refstart" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "start"
open Lean in
macro "refearliestBase" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "earliestBase"
open Lean in
macro "refeligible" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "eligible"
open Lean in
macro "refflag" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "flag"
open Lean in
macro "refnet" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "net"
open Lean in
macro "refbalances" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "balances"
open Lean in
macro "reflines" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "lines"
open Lean in
macro "refpredecessor" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "predecessor"
open Lean in
macro "refgenerators" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "generators"
open Lean in
macro "refbatteries" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "batteries"
open Lean in
macro "refoperating" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "operating"
open Lean in
macro "refinvestment" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "investment"
open Lean in
macro "refrealizedCost" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "realizedCost"
open Lean in
macro "refexpectedCost" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "expectedCost"
open Lean in
macro "refobservation" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "observation"

open WholeReference
open scoped BigOperators
namespace Chrono
variable {p : GParam}
set_option maxRecDepth 1200
set_option maxHeartbeats 140000
abbrev Stamp (p : Parameter) := ℕ × Option (O p)
def start (g : History p) : ℕ := refstart g
def base (d : Input p) (g : History p) : ℕ := refearliestBase d g
def elig (d : Input p) (g : History p) : Prop := refeligible d g
def tick (d : Input p) (s : Stamp p) := s.1 + Option.elim s.2 0 (fun i => d.recovery i)
def clock (d : Input p) (h : History p) :=
  h.foldl (fun s z => (tick d s + z.1, some z.2)) (1,none)
def ready (d : Input p) (h : History p) := tick d (clock d h)
abbrev visible (d : Input p) (h : History p) :=
  (∀ z ∈ h, 1 ≤ z.1 ∧ z.1 ≤ p.periods) ∧ (clock d h).1 ≤ p.periods ∧ h.length+1 ≤ p.periods

-- h stores gaps, oldest first. g stores absolute event dates, newest first.
def absolute (d : Input p) (h : History p) : History p :=
  h.foldl (fun g z => (base d g + z.1,z.2)::g) []
def relative (d : Input p) : History p → History p
| [] => []
| (j,o)::g => relative d g ++ [(j-base d g,o)]

lemma clockNext (d : Input p) (h : History p) (n : ℕ) (o : O p) :
    clock d (h++[(n,o)]) = (ready d h + n,some o) := by
  simp only [clock, List.foldl_append]
  rfl
lemma absNext (d : Input p) (h : History p) (n : ℕ) (o : O p) :
    absolute d (h++[(n,o)]) = (base d (absolute d h) + n,o)::absolute d h := by
  simp only [absolute,List.foldl_append]
  rfl
lemma clockEq (d : Input p) (h : History p) :
    (clock d h).1 = start (absolute d h) ∧ ready d h = base d (absolute d h) := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton h z ih =>
    rcases z with ⟨n,o⟩
    rw [ready,clockNext,absNext,ih.2]
    exact ⟨rfl,rfl⟩

lemma readyGE (d : Input p) (h : History p) : (clock d h).1 ≤ ready d h := Nat.le_add_right _ _
lemma validClock (d : Input p) (h : History p)
    (hz : ∀ z ∈ h, 1 ≤ z.1 ∧ z.1 ≤ p.periods) :
    h.length+1 ≤ (clock d h).1 := by
  induction h using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton h z ih =>
    rcases z with ⟨n,o⟩
    have h1 := (ih fun x hx => hz x (List.mem_append.mpr (Or.inl hx))).trans (readyGE d h)
    have hn : 1 ≤ n := (hz (n,o) (by simp)).1
    rw [clockNext,List.length_append,List.length_singleton]
    exact Nat.add_le_add h1 hn

lemma parent {d : Input p} {h : History p} {n : ℕ} {o : O p}
    (hv : visible d (h++[(n,o)])) : visible d h ∧ 1 ≤ n ∧ ready d h + n ≤ p.periods := by
  have hn : 1 ≤ n := (hv.1 (n,o) (by simp)).1
  have hb := hv.2.1
  rw [clockNext] at hb
  have he : ∀ z ∈ h, 1 ≤ z.1 ∧ z.1 ≤ p.periods :=
    fun z h => hv.1 z (List.mem_append.mpr (Or.inl h))
  have hc := (readyGE d h).trans ((Nat.le_add_right _ _).trans hb)
  exact ⟨⟨he,hc,(validClock d h he).trans hc⟩,hn,hb⟩

lemma child {d : Input p} {h : History p} (hv : visible d h)
    {n : ℕ} (hn : 1 ≤ n) (o : O p) (hb : ready d h + n ≤ p.periods) : visible d (h++[(n,o)]) := by
  have he : ∀ z ∈ h++[(n,o)], 1 ≤ z.1 ∧ z.1 ≤ p.periods := by
    intro z hz
    rcases List.mem_append.mp hz with hh|hh
    · exact hv.1 z hh
    · obtain rfl := List.mem_singleton.mp hh
      exact ⟨hn,(Nat.le_add_left _ _).trans hb⟩
  rw [←show (clock d (h++[(n,o)])).1 = ready d h + n by rw [clockNext]] at hb
  exact ⟨he,hb,(validClock d _ he).trans hb⟩

lemma absValid {d : Input p} {h : History p} (hv : visible d h) :
    elig d (absolute d h) ∧ relative d (absolute d h) = h := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨True.intro,rfl⟩
  | append_singleton h z ih =>
    rcases z with ⟨n,o⟩
    obtain ⟨h0,hn,hb⟩ := parent hv
    obtain ⟨ha,he⟩ := ih h0
    rw [absNext,←(clockEq d h).2]
    constructor
    · exact ⟨ha,by rw [(clockEq d h).2];exact Nat.lt_add_of_pos_right hn,hb⟩
    · rw [relative,he,←(clockEq d h).2,Nat.add_sub_cancel_left]

lemma relValid {d : Input p} (hp : 0 < p.periods) {g : History p} (he : elig d g) :
    visible d (relative d g) ∧ absolute d (relative d g) = g := by
  induction g with
  | nil => exact ⟨⟨by simp [relative],hp,hp⟩,rfl⟩
  | cons z g ih =>
    rcases z with ⟨j,o⟩
    change elig d g ∧ base d g < j ∧ j ≤ p.periods at he
    obtain ⟨hv,heq⟩ := ih he.1
    rw [relative]
    refine ⟨child hv (Nat.sub_pos_of_lt he.2.1) o ?_,?_⟩
    · rw [(clockEq d _).2,heq,Nat.add_sub_of_le he.2.1.le]
      exact he.2.2
    · rw [absNext,heq,Nat.add_sub_of_le he.2.1.le]


def fault (d : Input p) (c : Stamp p) (t : ℕ) (e : E p ⊕ G p) : ℝ :=
  if Option.elim c.2 False (fun o => e = d.failed o ∧ (c.1 ≤ t ∧ t ≤ c.1+d.recovery o))
  then 1 else 0
abbrev legal (d : Input p) (h : History p) (t : ℕ) :=
  visible d h ∧ ((clock d h).1 ≤ t ∧ t ≤ p.periods)
def domain (d : Input p) (x : Plan p) :=
  ∀ h t, if legal d h t then ∃ a, x.dispatch h t = some a else x.dispatch h t = none
def node (d : Input p) (x : Plan p) (f : History p → T p → Dispatch p → Prop) :=
  ∀ h, visible d h → ∀ t : T p, ∀ a,
    (clock d h).1 ≤ t.val+1 ∧ x.dispatch h (t.val+1) = some a → f h t a
def link (d : Input p) (x : Plan p) (f : Stamp p → T p → Dispatch p → Dispatch p → Prop) :=
  ∀ h, visible d h → ∀ w : T p, ∀ o, ready d h + (w.val+1) ≤ p.periods →
    ∀ t : T p, ∀ u a, t.val+1 = ready d h + (w.val+1) ∧ x.dispatch h t.val = some u ∧
      x.dispatch (h++[(w.val+1,o)]) (t.val+1) = some a →
      f (ready d h + (w.val+1),some o) t u a
lemma nodeAnd (d : Input p) (x : Plan p) (f g : History p → T p → Dispatch p → Prop) :
    node d x (fun h t a => f h t a ∧ g h t a) ↔ node d x f ∧ node d x g := by
  exact ⟨fun H => ⟨fun h vh t a ha => (H h vh t a ha).1, fun h vh t a ha => (H h vh t a ha).2⟩,
    fun H h vh t a ha => ⟨H.1 h vh t a ha,H.2 h vh t a ha⟩⟩
lemma linkAnd (d : Input p) (x : Plan p)
    (f g : Stamp p → T p → Dispatch p → Dispatch p → Prop) :
    link d x (fun h t u a => f h t u a ∧ g h t u a) ↔ link d x f ∧ link d x g := by
  exact ⟨fun H => ⟨fun h vh w o v t u a ha => (H h vh w o v t u a ha).1,
      fun h vh w o v t u a ha => (H h vh w o v t u a ha).2⟩,
    fun H h vh w o v t u a ha => ⟨H.1 h vh w o v t u a ha,H.2 h vh w o v t u a ha⟩⟩

def ramp (d : Input p) (c : Stamp p) (t : T p) (u a : Dispatch p) :=
  ∀ g, let z := fault d c (t.val+1) (.inr g)
       d.rampDown g - z*d.bigM ≤ a.active g-u.active g ∧
       a.active g-u.active g ≤ d.rampUp g + z*d.bigM
def energy (d : Input p) (t : T p) (u a : Dispatch p) :=
  ∀ b, a.energy b + a.beforeLoss b*d.step t = u.energy b
def busP (d : Input p) (t : T p) (a : Dispatch p) :=
  ∀ i, (∑ b, if d.atBattery b=i then a.actualP b else 0) +
    (∑ g, if d.atGenerator g=i then a.active g else 0) - d.activeDemand i t +
    a.shortageP i - a.surplusP i = refnet d a.flowP i
def busQ (d : Input p) (t : T p) (a : Dispatch p) :=
  ∀ i, (∑ b, if d.atBattery b=i then a.actualQ b else 0) +
    (∑ g, if d.atGenerator g=i then a.reactive g else 0) - d.reactiveDemand i t +
    a.shortageQ i - a.surplusQ i = refnet d a.flowQ i

def here (d : Input p) (x : Plan p) := fun (h : History p) (t : T p) (a : Dispatch p) =>
  (∀ i, 0 ≤ a.shortageP i ∧ 0 ≤ a.surplusP i ∧ 0 ≤ a.shortageQ i ∧ 0 ≤ a.surplusQ i) ∧
  busP d t a ∧ busQ d t a ∧
  (∀ e, a.flowP e^2+a.flowQ e^2 ≤ (1-fault d (clock d h) (t.val+1) (.inl e))*d.thermal e^2) ∧
  (∀ e, let z := fault d (clock d h) (t.val+1) (.inl e)
        let diff := a.voltage (d.head e)-a.voltage (d.tail e) +
          2*(d.resistance e*a.flowP e + d.reactance e*a.flowQ e);
        -(z*d.bigM) ≤ diff ∧ diff ≤ z*d.bigM) ∧
  (∀ i, d.minVoltage i ≤ a.voltage i ∧ a.voltage i ≤ d.maxVoltage i) ∧
  (∀ g, let m := 1-fault d (clock d h) (t.val+1) (.inr g)
        (m*0 ≤ a.active g ∧ a.active g ≤ m*d.maxActive g) ∧
        (m*d.minReactive g ≤ a.reactive g ∧ a.reactive g ≤ m*d.maxReactive g)) ∧
  (∀ b, a.actualP b^2+a.actualQ b^2 ≤ x.installed b^2) ∧
  (∀ b l, a.actualP b ≤ d.slope b l*a.beforeLoss b + d.intercept b l) ∧
  ((clock d h).1 < t.val+1 → ∀ u, x.dispatch h t.val = some u → ramp d (clock d h) t u a) ∧
  ((∀ b, 0 ≤ a.energy b ∧ a.energy b ≤ d.energyCapacity b) ∧
    ((clock d h).1 < t.val+1 → ∀ u, x.dispatch h t.val = some u → energy d t u a) ∧
    (h=[] ∧ t.val+1=1 → ∀ b, a.energy b + a.beforeLoss b*d.step t = d.initialEnergy b))
def arrive (d : Input p) (u : Dispatch p) :=
  (∀ g, 0 ≤ u.active g ∧ u.active g ≤ d.maxActive g) ∧
   (∀ b, 0 ≤ u.energy b ∧ u.energy b ≤ d.energyCapacity b)
def across (d : Input p) := fun (c : Stamp p) (t : T p) (u a : Dispatch p) =>
  arrive d u ∧
  ramp d c t u a ∧ energy d t u a

lemma splitRows (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔
      (∀ b, 0 ≤ x.installed b ∧ x.installed b ≤ d.powerCapacity b) ∧
      domain d x ∧ node d x (here d x) ∧ link d x (across d) := by
  -- Factor the repeated node and edge quantifiers, retaining their association.
  unfold here across
  simp only [nodeAnd,linkAnd]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,l,m,n,⟨o,r,s⟩,w,y,z⟩
    exact ⟨a,b,⟨c,e,f,g,h,i,j,l,m,n,o,r,s⟩,w,y,z⟩
  · rintro ⟨a,b,⟨c,e,f,g,h,i,j,l,m,n,o,r,s⟩,w,y,z⟩
    exact ⟨a,b,c,e,f,g,h,i,j,l,m,n,⟨o,r,s⟩,w,y,z⟩


def blank (p : Parameter) : Dispatch p := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def encode (d : Input p) (y : Policy p) : Plan p :=
  ⟨y.installed,fun h t => if legal d h t then some (y.dispatch (absolute d h) t) else none⟩
def decode (d : Input p) (x : Plan p) : Policy p :=
  ⟨x.installed,fun g t => (x.dispatch (relative d g) t).getD (blank p)⟩

def same (d : Input p) (x : Plan p) (y : Policy p) :=
  x.installed = y.installed ∧ domain d x ∧
    ∀ h t, legal d h t → x.dispatch h t = some (y.dispatch (absolute d h) t)
lemma encodeSame (d : Input p) (y : Policy p) : same d (encode d y) y := by
  refine ⟨rfl,?_,?_⟩
  · intro h t
    split <;> rename_i e <;> simp [encode,e]
    exact e
  · intro h t e
    exact if_pos e
lemma decodeSame {d : Input p} {x : Plan p} (hd : domain d x) : same d x (decode d x) := by
  refine ⟨rfl,hd,?_⟩
  intro h t v
  have hm := hd h t
  rw [if_pos v] at hm
  obtain ⟨a,ha⟩ := hm
  simp [decode,(absValid v.1).2,ha]
lemma flags (d : Input p) (h : History p) (t : ℕ) (e : E p ⊕ G p) :
    fault d (clock d h) t e = refflag d t e (absolute d h) := by
  induction h using List.reverseRecOn with
  | nil =>
    simp [fault,clock,Option.elim]; rfl
  | append_singleton h z _ =>
    rcases z with ⟨n,o⟩
    rw [clockNext,absNext,(clockEq d h).2]
    let j := base d (absolute d h) + n
    have ef : refflag d t e ((j,o)::absolute d h) =
        if j ≤ t ∧ t ≤ j+d.recovery o ∧ d.failed o=e then (1:ℝ) else 0 := rfl
    rw [ef]
    by_cases he : e = d.failed o <;> simp [fault,Option.elim,he,j,eq_comm (a:=d.failed o) (b:=e)]
lemma drop (z m a b : ℝ) :
    (-2*b-z*m ≤ a ∧ a ≤ -2*b+z*m) ↔ (-(z*m) ≤ a+2*b ∧ a+2*b ≤ z*m) := by
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

lemma translate {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    {h : History p} {t : ℕ} {a : Dispatch p} (hv : visible d h)
    (ht : (clock d h).1 ≤ t) (hp : t ≤ p.periods) (ha : x.dispatch h t = some a) :
    a = y.dispatch (absolute d h) t := Option.some.inj (ha.symm.trans (hs.2.2 h t ⟨hv,ht,hp⟩))

lemma continuing (h : History p) (t : ℕ) (ht : start h < t+1) :
    refpredecessor h (t+1) = h := by
  change (if t+1 = start h then h.tail else h) = h
  rw [if_neg ht.ne']
lemma entering {d : Input p} (h : History p) {t n : ℕ} (o : O p)
    (he : t+1 = ready d h + n) :
    refpredecessor (absolute d (h++[(n,o)])) (t+1) = absolute d h := by
  rw [absNext,←(clockEq d h).2,←he]
  exact if_pos rfl


def atRef (d : Input p) (y : Policy p) (g : History p) (t : T p) :=
  refbalances d (y.dispatch g (t.val+1)) t ∧ reflines d (y.dispatch g (t.val+1)) g (t.val+1) ∧
  refgenerators d y g (t.val+1) ∧ refbatteries d y g t
def prior (y : Policy p) (g : History p) (t : T p) :=
  y.dispatch (refpredecessor g (t.val+1)) t.val

lemma adjustments {d : Input p} {y : Policy p} {h : History p} {t : T p}
    (hr : atRef d y (absolute d h) t) (hn : t.val+1 > 1) :
    ramp d (clock d h) t (prior y (absolute d h) t) (y.dispatch (absolute d h) (t.val+1)) ∧
    energy d t (prior y (absolute d h) t) (y.dispatch (absolute d h) (t.val+1)) := by
  constructor
  · intro g
    simp only [flags]
    exact (hr.2.2.1 g).2.2.2.2 hn
  · intro b
    have he := (hr.2.2.2 b).1
    rw [if_neg (ne_of_gt hn)] at he
    exact eq_sub_iff_add_eq.mp he

lemma translateNode {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hf : (gold p).feasible d y) : node d x (here d x) := by
  rintro h vh t a ⟨ht,ha⟩
  obtain rfl := translate hs vh ht t.isLt ha
  have pos := (validClock d h vh.1)
  have hr : atRef d y (absolute d h) t :=
    hf.2 _ (absValid vh).1 t ((clockEq d h).1.ge.trans ht)
  have prev : (clock d h).1 < t.val+1 → ∀ u, x.dispatch h t.val = some u →
      ramp d (clock d h) t u (y.dispatch (absolute d h) (t.val+1)) ∧
      energy d t u (y.dispatch (absolute d h) (t.val+1)) := by
    intro hlt u hu
    obtain rfl := translate hs vh (by omega) (by omega) hu
    have hz := adjustments hr (by omega)
    have he : start (absolute d h) < t.val+1 := by rw [←(clockEq d h).1];exact hlt
    simpa only [prior,continuing _ _ he] using hz
  obtain ⟨b,l,g,c⟩ := hr
  refine ⟨fun i => (b i).2.2.2.2,fun i => (b i).1,fun i => (b i).2.1,
    ?_,?_,fun i => ⟨(b i).2.2.1,(b i).2.2.2.1⟩,?_,?_,fun i => (c i).2.2.2.2,
    fun hlt u hu => (prev hlt u hu).1,fun i => ⟨(c i).2.1,(c i).2.2.1⟩,
    fun hlt u hu => (prev hlt u hu).2,?_⟩
  · intro e
    rw [flags]
    exact (l e).1
  · intro e
    simp only [flags]
    exact (drop _ _ _ _).mp (l e).2
  · intro i
    simp only [flags,mul_zero]
    rw [mul_comm _ (d.maxActive i),mul_comm _ (d.minReactive i),mul_comm _ (d.maxReactive i)]
    exact ⟨⟨(g i).1,(g i).2.1⟩,(g i).2.2.1,(g i).2.2.2.1⟩
  · intro i
    rw [hs.1]
    exact (c i).2.2.2.1
  · rintro ⟨_,he⟩ i
    have h0 := (c i).1
    rw [if_pos he] at h0
    exact eq_sub_iff_add_eq.mp h0

lemma inherited {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hd : (gold p).accepts d) (hf : (gold p).feasible d y) {h : History p} (vh : visible d h)
    {n : ℕ} (hn : (clock d h).1 ≤ n) (hp : n ≤ p.periods) :
    arrive d (y.dispatch (absolute d h) n) := by
  have hv := validClock d h vh.1
  obtain ⟨m,hm⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  subst n
  let t : T p := ⟨m,by omega⟩
  have hr : atRef d y (absolute d h) t :=
    hf.2 _ (absValid vh).1 t ((clockEq d h).1.ge.trans hn)
  refine ⟨?_,fun b => ⟨(hr.2.2.2 b).2.1,(hr.2.2.2 b).2.2.1⟩⟩
  intro g
  have hb := (hr.2.2.1 g).2.1
  have hz : 0 ≤ refflag d (t.val+1) (.inr g) (absolute d h) := by
    rw [←flags]
    unfold fault
    split <;> norm_num
  exact ⟨(hr.2.2.1 g).1,hb.trans (mul_le_of_le_one_right
    ((hd.2.2.2.2.2.2.2.1 g).2.1) (sub_le_self _ hz))⟩


lemma translateLink {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hd : (gold p).accepts d) (hf : (gold p).feasible d y) : link d x (across d) := by
  rintro h vh w o hw t u a ⟨eq,hu,ha⟩
  let g := h++[(w.val+1,o)]
  have vg : visible d g := child vh (by omega) o hw
  have pos := (validClock d h vh.1).trans (readyGE d h)
  have he : (clock d g).1 = t.val+1 := by
    rw [show g=h++[(w.val+1,o)] from rfl,clockNext]
    exact eq.symm
  have u1 : (clock d h).1 ≤ t.val := (readyGE d h).trans (by omega)
  obtain rfl := translate hs vh u1 (Nat.le_of_lt t.isLt) hu
  obtain rfl := translate hs vg he.le t.isLt ha
  have hr : atRef d y (absolute d g) t :=
    hf.2 _ (absValid vg).1 t ((clockEq d g).1.ge.trans he.le)
  have hz := adjustments hr (by omega)
  have hstamp : clock d g = (ready d h + (w.val+1),some o) := clockNext _ _ _ _
  have hp : refpredecessor (absolute d g) (t.val+1) = absolute d h := entering h o eq
  refine ⟨inherited hs hd hf vh u1 t.isLt.le,?_⟩
  simpa only [prior,hstamp,hp] using hz

lemma toRows {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hd : (gold p).accepts d) (hf : (gold p).feasible d y) : (submitted p).feasible d x :=
  (splitRows _ _).mpr ⟨fun b => by rw [hs.1];exact hf.1 b, hs.2.1,
    translateNode hs hf,translateLink hs hd hf⟩


lemma atFirst {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hl : link d x (across d)) {h : History p} (hv : visible d h)
    {t : T p} (he : (clock d h).1 = t.val+1) (hn : t.val+1 > 1) :
    ramp d (clock d h) t (prior y (absolute d h) t) (y.dispatch (absolute d h) (t.val+1)) ∧
    energy d t (prior y (absolute d h) t) (y.dispatch (absolute d h) (t.val+1)) := by
  cases h using List.reverseRecOn with
  | nil =>
    change 1 = t.val+1 at he
    omega
  | append_singleton h z =>
    rcases z with ⟨n,o⟩
    obtain ⟨vh,h1,h2⟩ := parent hv
    have h3 := (validClock d h vh.1).trans (readyGE d h)
    have eq : t.val+1 = ready d h + n := by rw [←he,clockNext]
    have h4 : (clock d h).1 ≤ t.val := (readyGE d h).trans (by omega)
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    let w : T p := ⟨m,by omega⟩
    have hu := hs.2.2 h t.val ⟨vh,h4,t.isLt.le⟩
    have ha := hs.2.2 (h++[(m+1,o)]) (t.val+1) ⟨hv,he.le,t.isLt⟩
    have hz := (hl h vh w o h2 t _ _ ⟨eq,hu,ha⟩).2
    rw [prior,entering h o eq,clockNext]
    exact hz

lemma recoverPoint {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hc : node d x (here d x)) (hl : link d x (across d)) {h : History p}
    (vh : visible d h) (t : T p) (ht : (clock d h).1 ≤ t.val+1) :
    atRef d y (absolute d h) t := by
  have hr := hc h vh t _ ⟨ht,hs.2.2 _ _ ⟨vh,ht,t.isLt⟩⟩
  rcases hr with ⟨sl,bp,bq,th,dr,vol,act,conv,seg,rp,eng,ep,e0⟩
  have prev : t.val+1 > 1 →
      ramp d (clock d h) t (prior y (absolute d h) t) (y.dispatch (absolute d h) (t.val+1)) ∧
      energy d t (prior y (absolute d h) t) (y.dispatch (absolute d h) (t.val+1)) := by
    intro hn
    rcases eq_or_lt_of_le ht with he | he
    · exact atFirst hs hl vh he hn
    · have hu := hs.2.2 h t.val ⟨vh,by omega,t.isLt.le⟩
      have hv := (clockEq d h).1.ge.trans_lt he
      rw [prior, continuing _ _ hv]
      exact ⟨rp he _ hu,ep he _ hu⟩
  refine ⟨fun i => ⟨bp i,bq i,(vol i).1,(vol i).2,sl i⟩,?_,?_,?_⟩
  · intro e
    have a := th e
    have b := dr e
    simp only [flags] at a b
    exact ⟨a,(drop _ _ _ _).mpr b⟩
  · intro g
    have a := act g
    simp only [flags,mul_zero] at a
    rw [mul_comm _ (d.maxActive g),mul_comm _ (d.minReactive g),mul_comm _ (d.maxReactive g)] at a
    refine ⟨a.1.1,a.1.2,a.2.1,a.2.2,?_⟩
    intro hn
    have m := (prev hn).1 g
    simp only [flags] at m
    exact m
  · intro b
    rw [hs.1] at conv
    refine ⟨?_,(eng b).1,(eng b).2,conv b,seg b⟩
    by_cases he : t.val+1 = 1
    · have h0 : h = [] := List.length_eq_zero.mp (by have := validClock d h vh.1;omega)
      rw [if_pos he]
      exact eq_sub_iff_add_eq.mpr (e0 ⟨h0,he⟩ b)
    · rw [if_neg he]
      exact eq_sub_iff_add_eq.mpr ((prev (by omega)).2 b)

lemma toRef {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hd : (gold p).accepts d) (hf : (submitted p).feasible d x) : (gold p).feasible d y := by
  obtain ⟨inv,_,hc,hl⟩ := (splitRows d x).mp hf
  rw [hs.1] at inv
  refine ⟨inv,?_⟩
  intro g hg t
  dsimp only
  intro ht
  obtain ⟨vh,he⟩ := relValid hd.1 hg
  have h : (clock d (relative d g)).1 ≤ t.val + 1 := by rw [(clockEq d _).1,he];exact ht
  have hr := recoverPoint hs hc hl vh t h
  rw [he] at hr
  exact hr


def amount (d : Input p) (a : Dispatch p) :=
    (∑ i, d.penalty*(a.shortageP i+a.surplusP i+a.shortageQ i+a.surplusQ i)) +
    ∑ g, (d.quadraticCost g*(a.active g)^2 + d.linearCost g*a.active g)
def quote (d : Input p) (x : Plan p) (h : History p) (t : T p) :=
  sSup {z : ℝ | ∃ a, x.dispatch h (t.val+1) = some a ∧ z = amount d a}
def cost (d : Input p) (x : Plan p) (h : History p) (stop : ℕ) :=
  ∑ t : T p, if ((clock d h).1 : ℤ) ≤ ((t.val+1 : ℕ) : ℤ) ∧
    ((t.val+1 : ℕ) : ℤ) ≤ min ((stop : ℤ)-1) (p.periods : ℤ) then quote d x h t else 0
def simulated (d : Input p) (x : Plan p) :=
  Nat.rec (motive:=fun _ => History p → ℝ) (fun _ => 0)
  (fun _ cont h => ∑ w : T p, ∑ o : O p,
      let j := ready d h + (w.val+1)
      d.waitingMass w * d.scenarioMass o *
        (cost d x h j + if j ≤ p.periods then cont (h++[(w.val+1,o)]) else 0))
lemma bill (d : Input p) (x : Plan p) :
    (submitted p).value d x =
      (∑ b, d.investCost b*x.installed b) + simulated d x p.periods [] := rfl

lemma readQuote {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    {h : History p} (vh : visible d h) {t : T p} (ht : (clock d h).1 ≤ t.val+1) :
    quote d x h t = amount d (y.dispatch (absolute d h) (t.val+1)) := by
  unfold quote
  have eq := hs.2.2 h (t.val+1) ⟨vh,ht,t.isLt⟩
  simp only [eq,Option.some.injEq,exists_eq_left']
  exact csSup_singleton (amount d (y.dispatch (absolute d h) (t.val+1)))

lemma readCost {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    {h : History p} (vh : visible d h) (j : ℕ) :
    cost d x h j = refrealizedCost d y (absolute d h) j := by
  change _ = ∑ t : T p, if start (absolute d h) ≤ t.val+1 ∧ t.val+1 < j then
    amount d (y.dispatch (absolute d h) (t.val+1)) else 0
  unfold cost
  apply Finset.sum_congr rfl
  intro t _
  rw [←(clockEq d h).1]
  have ht := t.isLt
  by_cases he : (clock d h).1 ≤ t.val+1 ∧ t.val+1 < j
  · rw [if_pos he]
    rw [if_pos (by omega)]
    exact readQuote hs vh he.1
  · rw [if_neg he,if_neg (by omega)]

def expected (d : Input p) (y : Policy p) (n : ℕ) (g : History p) := refexpectedCost d y n g
lemma unfoldCost (d : Input p) (y : Policy p) (n : ℕ) (g : History p) :
    expected d y (n+1) g =
    ∑ w : T p, ∑ o : O p,
      let j := base d g + w.val + 1
      d.waitingMass w * d.scenarioMass o * (refrealizedCost d y g j +
        if j ≤ p.periods then expected d y n ((j,o)::g) else 0) := by rfl

lemma readExpected {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    {h : History p} (vh : visible d h) (n : ℕ)
    (hb : p.periods+1 ≤ (clock d h).1 + n) :
    simulated d x n h = expected d y (n+1) (absolute d h) := by
  induction n generalizing h with
  | zero => have := vh.2.1;omega
  | succ n ih =>
    rw [unfoldCost]
    unfold simulated
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro o _
    dsimp only
    rw [←(clockEq d h).2,Nat.add_assoc,readCost hs vh]
    by_cases he : ready d h + (w.val+1) ≤ p.periods
    · rw [if_pos he,if_pos he]
      have hl : p.periods+1 ≤ (clock d (h++[(w.val+1,o)])).1+n := by
        rw [clockNext]
        have := readyGE d h
        dsimp only
        omega
      have ht := ih (child vh (by omega) o he) hl
      rw [absNext,←(clockEq d h).2] at ht
      rw [← ht];rfl
    · rw [if_neg he,if_neg he]

lemma value {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hp : 0 < p.periods) :
    (submitted p).value d x = (gold p).value d y := by
  have vh : visible d [] := ⟨by simp,hp,hp⟩
  have e := readExpected hs vh p.periods (by change _ ≤ 1+p.periods;omega)
  rw [bill,hs.1,e]
  rfl



-- Decode the coordinate system only. No operational variable is selected by
-- this map: legal entries are present, extra entries are forced to none.
def model (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with observe := fun d x => (gold p).observe d (decode d x) }
lemma unique {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y) :
    encode d y = x := by
  have eq : (encode d y).dispatch = x.dispatch := by
    funext h t
    by_cases h1 : legal d h t
    · exact (if_pos h1).trans (hs.2.2 h t h1).symm
    · have h2 := hs.2.1 h t
      rw [if_neg h1] at h2
      exact (if_neg h1).trans h2.symm
  exact congrArg₂ Plan.mk hs.1.symm eq
lemma canonical {d : Input p} {x : Plan p} {y : Policy p} (hs : same d x y)
    (hp : 0 < p.periods) :
    (model p).observe d x = (gold p).observe d y := by
  let project := fun z : Policy p => fun g t =>
    if elig d g ∧ start g ≤ t ∧ t ≤ p.periods then some (z.dispatch g t) else none
  have eq : project (decode d x) = project y := by
    funext g t
    dsimp only [project]
    split
    · rename_i hv
      obtain ⟨hh,he⟩ := relValid hp hv.1
      have ht : (clock d (relative d g)).1 ≤ t := by rw [(clockEq d _).1,he]; exact hv.2.1
      have ha := hs.2.2 _ _ ⟨hh,ht,hv.2.2⟩
      rw [he] at ha
      simp [decode,ha]
    · rfl
  exact congrArg₂ Plan.mk hs.1 eq

end Chrono
open Chrono

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (Chrono.model p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=Chrono.model p) rfl
  · intro d hd y hy
    have h := encodeSame d y
    exact ⟨encode d y,toRows h hd hy,canonical h hd.1,value h hd.1⟩
  · intro d hd x hx
    have h := decodeSame ((splitRows d x).mp hx).2.1
    exact ⟨decode d x,toRef h hd hx,rfl,(value h hd.1).symm⟩
end
#print axioms Chrono.unique
#print axioms Chrono.relValid
#print axioms Chrono.absValid
#print axioms effective

#check effective

#check Chrono.unique
#check Chrono.relValid
#check Chrono.absValid
#check effective
