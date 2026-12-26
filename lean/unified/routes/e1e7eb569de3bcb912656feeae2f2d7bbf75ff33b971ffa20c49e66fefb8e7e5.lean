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
macro "refbranchOn" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "branchOn"
open Lean in
macro "refgenOn" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "genOn"
open Lean in
macro "refresponds" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "responds"
open Lean in
macro "reffixed" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "fixed"
open Lean in
macro "refshuntLimit" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "shuntLimit"
open Lean in
macro "refinSegment" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "inSegment"
open Lean in
macro "refunitCost" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "unitCost"
open Lean in
macro "refflow" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "flow"
open Lean in
macro "refbounds" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "bounds"
open Lean in
macro "refratings" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "ratings"
open Lean in
macro "refbalance" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "balance"
open Lean in
macro "refsaturation" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "saturation"
open Lean in
macro "refresponse" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "response"
open Lean in
macro "refinterpolation" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "interpolation"
open Lean in
macro "refpenalty" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "penalty"
open Lean in
macro "refvalid" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "valid"

open WholeReference
open scoped BigOperators
namespace GridAC
variable {p : GParam}
set_option maxHeartbeats 180000
set_option maxRecDepth 1600
abbrev Meter (p : GParam) := C p → E p → Bool → Bool → ℝ
abbrev Wire (p : GParam) := Plan p × (C p → I p → ℝ) × (C p → I p → ℝ) ×
  (C p → G p → ℝ) × (C p → G p → ℝ) × (K p → ℝ) × Meter p ×
  (G p → ℕ → ℝ) × (C p → I p → Bool → Bool → Fin 3 → ℝ) × (C p → E p → Fin 3 → ℝ)
def decode (x : Wire p) : Run p where
  state := fun s => ⟨x.2.1 s, x.2.2.1 s, x.1.shunt s, x.2.2.2.1 s, x.2.2.2.2.1 s,
      x.2.2.2.2.2.2.2.2.1 s, x.2.2.2.2.2.2.2.2.2 s⟩
  delta := x.2.2.2.2.2.1
  weights := fun g i => x.2.2.2.2.2.2.2.1 g i.val
def meter (x : Wire p) := x.2.2.2.2.2.2.1

abbrev activeG (d : Input p) (s : C p) (g : G p) :=
  (d.gen g).online = true ∧ ¬∃ k, s = some k ∧ d.outage k = .inr g
abbrev activeE (d : Input p) (s : C p) (e : E p) :=
  (d.branch e).online = true ∧ ¬∃ k, s = some k ∧ d.outage k = .inl e
def affected (d : Input p) (k : K p) (g : G p) :=
  (∃ e, d.outage k = .inl e ∧
    (d.area (d.branch e).fromBus = d.area (d.gen g).bus ∨ d.area (d.branch e).toBus = d.area (d.gen g).bus)) ∨
  ∃ j, d.outage k = .inr j ∧ d.area (d.gen j).bus = d.area (d.gen g).bus
-- The frozen transcription bound the scenario index twice. The text requires
-- g ∈ G_k for the *outer* k in all three contingency response clauses.
def alive (capture : Bool) (d : Input p) (k : K p) (g : G p) :=
  (d.gen g).online = true ∧ ¬∃ j, some (if capture then j else k) = some j ∧ d.outage j = .inr g
def bound (d : Input p) (i : I p) (up : Bool) :=
  let block := fun b : Fin 8 => (d.blockCount i b : ℝ)*d.blockSusceptance i b/d.base
  ∑ b, if d.switched i = true ∧ (∀ j ≤ b, block j ≠ 0) then
    (if up then max 0 (block b) else min 0 (block b)) else 0
def segment (d : Input p) (s : Fin 3) (y : ℝ) :=
  (y ≥ 0 ∧ (s.val=0 → y ≤ 2/d.base)) ∧ (s.val=1 → y ≤ 50/d.base)
def changeRule (val lo hi diff : ℝ) :=
  (val ≥ lo ∧ diff ≤ 0 ∧ (val-lo)*diff=0) ∨
  (val ≤ hi ∧ diff ≥ 0 ∧ (hi-val)*diff=0)
abbrev endpoint (b : Branch p) (t : Bool) := if t then b.toBus else b.fromBus
def formulas (b : Branch p) (x : State p) (t trans : Bool) : ℝ × ℝ :=
  let i := endpoint b t
  let j := if t then b.fromBus else b.toBus
  let div := b.resistance*b.resistance+b.reactance*b.reactance
  let g := b.resistance/div
  let r := -b.reactance/div
  let tap := if trans then b.winding1/b.winding2 else 1
  let shift := b.degrees*Real.pi/180
  let a := x.angle i - x.angle j
  let θ := if trans then a+(if t then shift else -shift) else a
  let vi := x.voltage i
  let vj := x.voltage j
  let Gs := if trans then (if t then g else g/(tap*tap)+b.magG) else g
  let Bs := if trans then (if t then r else r/(tap*tap)+b.magB) else r+b.charge/2
  (Gs*(vi*vi)-(vi*vj)*(g/tap*Real.cos θ+r/tap*Real.sin θ),
   -Bs*(vi*vi)+(vi*vj)*(r/tap*Real.cos θ-g/tap*Real.sin θ))
def flux (d : Input p) (s : C p) (x : State p) (f : E p → Bool → Bool → ℝ) (t : Bool)
    (e : E p) (trans : Bool) :=
  let y := formulas (d.branch e) x t trans
  f e t false = y.1 ∧ f e t true = y.2
def fixedSum {n : ℕ} (d : Input p) (a : Fin n → Fixed p) (i : I p) (r : Bool) :=
  ∑ j, if (a j).online = true ∧ (a j).bus=i then
    (if r then (a j).reactive else (a j).active) / d.base else 0
def conservation (d : Input p) (s : C p) (x : State p) (f : E p → Bool → Bool → ℝ)
    (i : I p) (r : Bool) :=
  let supplies := ∑ g, if activeG d s g ∧ (d.gen g).bus=i then
    (if r then x.reactive g else x.active g) else 0
  let leaves := ∑ e, ∑ t, if activeE d s e ∧ endpoint (d.branch e) t = i then f e t r else 0
  let sh := fixedSum d d.fixedShunt i r
  supplies - fixedSum d d.load i r + (if r then sh+x.shunt i else -sh)*(x.voltage i*x.voltage i)
   - leaves = ∑ j, (x.busSlack i r true j - x.busSlack i r false j)
def post (s : C p) := if s = none then false else true
def rating (d : Input p) (s : C p) (x : State p) (f : E p → Bool → Bool → ℝ) (e : E p) (t : Bool) :=
  let b := d.branch e
  let cap := b.rating (post s)/d.base
  let total := (if b.transformer then cap else cap*x.voltage (endpoint b t)) + ∑ j, x.branchSlack e j
  f e t false*f e t false + f e t true*f e t true ≤ total*total

def rows (capture : Bool) (d : Input p) (v : Run p) (z : Plan p) (f : Meter p) :=
  (∀ g, (v.state none).active g = z.active g ∧ (v.state none).reactive g = z.reactive g ∧
    ((d.gen g).online = true →
      (∀ h, v.weights g h ≥ 0) ∧ (∑ h, v.weights g h) = 1 ∧
      z.active g = ∑ h, d.sampleMW g h * v.weights g h / d.base)) ∧
  (∀ s i r plus j, segment d j ((v.state s).busSlack i r plus j)) ∧
  (∀ s e j, segment d j ((v.state s).branchSlack e j)) ∧
  (∀ s i, ((v.state s).voltage i ≥ d.loV (post s) i ∧ (v.state s).voltage i ≤ d.hiV (post s) i) ∧
    ((v.state s).shunt i ≥ bound d i false ∧ (v.state s).shunt i ≤ bound d i true)) ∧
  (∀ s g, activeG d s g →
      ((v.state s).active g ≥ (d.gen g).loP/d.base ∧ (v.state s).active g ≤ (d.gen g).hiP/d.base) ∧
      ((v.state s).reactive g ≥ (d.gen g).loQ/d.base ∧ (v.state s).reactive g ≤ (d.gen g).hiQ/d.base)) ∧
  (∀ s g, ¬activeG d s g → (v.state s).active g=0 ∧ (v.state s).reactive g=0) ∧
  (v.state none).angle d.reference=0 ∧
  (∀ s e t, activeE d s e ∧ ¬(d.branch e).transformer = true → flux d s (v.state s) (f s) t e false) ∧
  (∀ s e t, activeE d s e ∧ (d.branch e).transformer = true → flux d s (v.state s) (f s) t e true) ∧
  (∀ s i, conservation d s (v.state s) (f s) i false) ∧
  (∀ s i, conservation d s (v.state s) (f s) i true) ∧
  (∀ s e t, activeE d s e → rating d s (v.state s) (f s) e t) ∧
  (∀ k g, alive capture d k g ∧ ¬affected d k g → (v.state (some k)).active g=z.active g) ∧
  (∀ k g, alive capture d k g ∧ affected d k g →
    changeRule ((v.state (some k)).active g) ((d.gen g).loP/d.base) ((d.gen g).hiP/d.base)
     (z.active g+(d.gen g).alpha*v.delta k-(v.state (some k)).active g)) ∧
  (∀ k g, alive capture d k g →
    changeRule ((v.state (some k)).reactive g) ((d.gen g).loQ/d.base) ((d.gen g).hiQ/d.base)
     ((v.state none).voltage (d.gen g).bus-(v.state (some k)).voltage (d.gen g).bus))

theorem verbatim (d : Input p) (x : Wire p) :
    (submitted p).feasible d x ↔ rows true d (decode x) x.1 (meter x) := by
  exact Iff.rfl
def faithful (d : Input p) (x : Wire p) := rows false d (decode x) x.1 (meter x)

lemma gen (d : Input p) (s : C p) (g : G p) : activeG d s g ↔ refgenOn d s g = true := by
  change _ ↔ ((d.gen g).online && match s with
    | none => true
    | some k => d.outage k != .inr g) = true
  cases s <;> simp [activeG,bne_iff_ne]
  rename_i k
  cases he : d.outage k <;> intro _online
  · simp; rfl
  · rename_i j
    change (¬ Sum.inr (α:=E p) j = Sum.inr g) ↔ (j != g) = true
    simp [bne_iff_ne]
lemma line (d : Input p) (s : C p) (e : E p) : activeE d s e ↔ refbranchOn d s e = true := by
  change _ ↔ ((d.branch e).online && match s with
    | none => true
    | some k => d.outage k != .inl e) = true
  cases s <;> simp [activeE,bne_iff_ne]
  rename_i k
  cases he : d.outage k <;> intro _online
  · rename_i j
    change (¬ Sum.inl (β:=G p) j = Sum.inl e) ↔ (j != e) = true
    simp [bne_iff_ne]
  · simp; rfl
lemma area (d : Input p) (k : K p) (g : G p) : affected d k g ↔ refresponds d k g = true := by
  change _ ↔ (match d.outage k with
    | .inr v => d.area (d.gen g).bus == d.area (d.gen v).bus
    | .inl e => d.area (d.gen g).bus == d.area (d.branch e).fromBus ||
               d.area (d.gen g).bus == d.area (d.branch e).toBus) = true
  cases he : d.outage k <;> simp [affected,he] <;> first | exact eq_comm | exact or_congr eq_comm eq_comm
lemma shunt (d : Input p) (i : I p) (b : Bool) : bound d i b = refshuntLimit d i b := by
  let block := fun j : Fin 8 => (d.blockCount i j : ℝ)*d.blockSusceptance i j/d.base
  change _ = if d.switched i then ∑ j, if ∀ k ≤ j, block k ≠ 0 then
      (if b then max 0 (block j) else min 0 (block j)) else 0
    else 0
  cases he : d.switched i <;> simp [bound,he,block]
lemma seg (d : Input p) (s : Fin 3) (y : ℝ) : segment d s y ↔ refinSegment d s y := by
  change (0 ≤ y ∧ (s.val=0 → y ≤ 2/d.base)) ∧ (s.val=1 → y ≤ 50/d.base) ↔
    0 ≤ y ∧ (s=0 → y ≤ 2/d.base) ∧ (s=1 → y ≤ 50/d.base)
  simp only [and_assoc,Fin.ext_iff];rfl
lemma sat (a l h r : ℝ) : changeRule a l h r ↔ refsaturation a l h r := by
  change _ ↔ (0 ≤ a-l ∧ r ≤ 0 ∧ (a-l)*r=0) ∨ (a-h ≤ 0 ∧ 0 ≤ r ∧ (a-h)*r=0)
  have e : (a-h)*r = -( (h-a)*r) := by ring
  simp only [changeRule,e,neg_eq_zero,sub_nonneg,sub_nonpos,ge_iff_le]

lemma postEq (s : C p) : post s = s.isSome := by cases s <;> rfl

def acFlow (d : Input p) (x : State p) (e : E p) (t : Bool) : ℝ × ℝ := refflow d x e t
lemma flow_eq (d : Input p) (x : State p) (e : E p) (t : Bool) :
    formulas (d.branch e) x t (d.branch e).transformer = acFlow d x e t := by
  have sq' (a : ℝ) : a * a = a^2 := (sq a).symm
  change _ = (let z := d.branch e
                let i := if t then z.toBus else z.fromBus
                let j := if t then z.fromBus else z.toBus
                let g := z.resistance/(z.resistance^2+z.reactance^2)
                let b := -z.reactance/(z.resistance^2+z.reactance^2)
                let tap := if z.transformer then z.winding1/z.winding2 else 1
                let phase := if z.transformer then z.degrees*Real.pi/180 else 0
                let theta := x.angle i-x.angle j+(if t then phase else -phase)
                let selfG := if z.transformer && !t then g/tap^2+z.magG else g
                let selfB := if z.transformer then (if t then b else b/tap^2+z.magB) else b+z.charge/2
                let mag := x.voltage i*x.voltage j
                (selfG*(x.voltage i)^2-(g/tap*Real.cos theta+b/tap*Real.sin theta)*mag,
                 -selfB*(x.voltage i)^2+(b/tap*Real.cos theta-g/tap*Real.sin theta)*mag))
  cases ht : (d.branch e).transformer <;> cases t <;>
    simp only [formulas,endpoint,ht,if_true,
      Bool.false_eq_true,if_false,sq',Bool.not_true,Bool.not_false,Bool.and_false,Bool.and_true,neg_zero,
      add_zero,mul_comm]


def Good (d : Input p) (s : C p) (x : State p) (f : E p → Bool → Bool → ℝ) :=
  ∀ e t, activeE d s e →
    f e t false = (acFlow d x e t).1 ∧ f e t true = (acFlow d x e t).2

lemma sumBool (f : Bool → ℝ) : ∑ t, f t = f false + f true := by
  have he : (Finset.univ : Finset Bool) = {false,true} := by decide
  simp [he]
lemma fixed_eq {n : ℕ} (d : Input p) (a : Fin n → Fixed p) (i : I p) (r : Bool) :
    fixedSum d a i r = reffixed a i r / d.base := by
  change _ = (∑ j, if (a j).online ∧ (a j).bus = i then
    (if r then (a j).reactive else (a j).active) else 0)/d.base
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

lemma routes {d : Input p} {s : C p} {x : State p} {f : E p → Bool → Bool → ℝ}
    (hf : Good d s x f) (i : I p) (r : Bool) :
    (∑ e, ∑ t, if activeE d s e ∧ endpoint (d.branch e) t=i then f e t r else 0) =
    ∑ e, if refbranchOn d s e then
      let y := fun t => if r then (acFlow d x e t).2 else (acFlow d x e t).1
      (if (d.branch e).fromBus = i then y false else 0) +
      (if (d.branch e).toBus = i then y true else 0) else 0 := by
  apply Finset.sum_congr rfl
  intro e _
  rw [sumBool]
  simp only [←line]
  by_cases h : activeE d s e
  · have iff : activeE d s e ↔ True := iff_true_intro h
    cases r <;> simp [iff,endpoint,(hf e false h).1,(hf e true h).1,
      (hf e false h).2,(hf e true h).2]
  · simp [h]

lemma balance {d : Input p} {s : C p} {x : State p} {f : E p → Bool → Bool → ℝ}
    (hf : Good d s x f) :
    (∀ i r, conservation d s x f i r) ↔ refbalance d s x := by
  simp only [conservation, routes hf, gen, fixed_eq, Finset.sum_sub_distrib, ← sq]
  rfl

lemma ratings {d : Input p} {s : C p} {x : State p} {f : E p → Bool → Bool → ℝ}
    (hf : Good d s x f) :
    (∀ e t, activeE d s e → rating d s x f e t) ↔ refratings d s x := by
  let cap := fun e t => (d.branch e).rating s.isSome/d.base *
    (if (d.branch e).transformer then 1 else x.voltage (endpoint (d.branch e) t))
  have eq (e : E p) (t : Bool) (h : activeE d s e) : rating d s x f e t ↔
      (acFlow d x e t).1^2+(acFlow d x e t).2^2 ≤ (cap e t+∑ j,x.branchSlack e j)^2 := by
    cases hb : (d.branch e).transformer <;>
      simp [rating,cap,postEq,hb,(hf e t h).1,(hf e t h).2,sq]
  constructor
  · intro h e he t
    exact (eq e t ((line _ _ _).mpr he)).mp (h e t ((line _ _ _).mpr he))
  · intro h e t he
    exact (eq e t he).mpr (h e ((line _ _ _).mp he) t)


def observe (v : Run p) : Plan p :=
  ⟨(v.state none).active,(v.state none).reactive,fun s => (v.state s).shunt⟩
lemma reading {d : Input p} {v : Run p} {z : Plan p} {f : Meter p}
    (hr : rows false d v z f) (hs : (fun s => (v.state s).shunt) = z.shunt) :
    observe v = z := by
  have ha : (v.state none).active = z.active := funext fun g => (hr.1 g).1
  have hb : (v.state none).reactive = z.reactive := funext fun g => (hr.1 g).2.1
  exact (by unfold observe; rw [ha,hb,hs])

lemma calcEq (m w b : ℝ) : m*w/b = m/b*w := by ring

lemma extract {d : Input p} {v : Run p} {f : Meter p}
    (hr : rows false d v (observe v) f) : (gold p).feasible d v := by
  rcases hr with ⟨inter,bsl,esl,vol,online,offline,ref,plain,trans,ca,cr,rat,stay,act,react⟩
  have hf (s : C p) : Good d s (v.state s) (f s) := by
    intro e t he
    have h : flux d s (v.state s) (f s) t e (d.branch e).transformer := by
      cases b : (d.branch e).transformer
      · exact plain s e t ⟨he,by simp [b]⟩
      · exact trans s e t ⟨he,b⟩
    simp only [flux,flow_eq] at h
    exact h
  refine ⟨ref,?_,?_,?_⟩
  · intro k g hg
    have ha : alive false d k g := (gen _ _ _).mpr hg
    refine ⟨?_,(sat _ _ _ _).mp (react k g ha)⟩
    dsimp only
    split
    · rename_i h
      exact (sat _ _ _ _).mp (act k g ⟨ha,(area _ _ _).mpr h⟩)
    · rename_i h
      exact stay k g ⟨ha,fun hx => h ((area _ _ _).mp hx)⟩
  · intro g hg
    obtain ⟨a,b,c⟩ := (inter g).2.2 hg
    exact ⟨a,b,by simpa only [calcEq,observe] using c.symm⟩
  · intro s
    refine ⟨⟨?_,?_,?_⟩,(ratings (hf s)).mp (rat s),(balance (hf s)).mp ?_⟩
    · intro i
      obtain ⟨⟨a,b⟩,c,w⟩ := vol s i
      rw [postEq] at a b
      rw [shunt] at c w
      exact ⟨a,b,c,w,fun r plus j => (seg _ _ _).mp (bsl s i r plus j)⟩
    · intro g
      dsimp only
      split
      · rename_i ho
        obtain ⟨⟨a,b⟩,c,w⟩ := online s g ((gen _ _ _).mpr ho)
        exact ⟨a,b,c,w⟩
      · rename_i ho
        exact offline s g (fun h => ho ((gen _ _ _).mp h))
    · exact fun e _ j => (seg _ _ _).mp (esl s e j)
    · intro i r
      cases r
      · exact ca s i
      · exact cr s i


def clean (d : Input p) (v : Run p) : Run p where
  state := fun s => { v.state s with
    branchSlack := fun e j => if (d.branch e).online then (v.state s).branchSlack e j else 0 }
  delta := v.delta
  weights := v.weights
def physical (d : Input p) (v : Run p) : Meter p := fun s e t r =>
  if r then (acFlow d (v.state s) e t).2 else (acFlow d (v.state s) e t).1
lemma physicalGood (d : Input p) (v : Run p) (s : C p) :
    Good d s (v.state s) (physical d v s) := fun _ _ _ => ⟨rfl,rfl⟩

lemma restore {d : Input p} (hd : (gold p).accepts d) {v : Run p}
    (hv : (gold p).feasible d v) :
    rows false d (clean d v) (observe v) (physical d v) := by
  obtain ⟨href,hresp,hint,hs⟩ := hv
  have hp := hd.2.1
  have gg (s : C p) (g : G p) := ((hs s).1.2.1 g)
  have hx (s : C p) (e : E p) (t : Bool) :
      flux d s ((clean d v).state s) (physical d v s) t e (d.branch e).transformer := by
    simp only [flux,flow_eq]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,href,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g
    refine ⟨rfl,rfl,fun h => ?_⟩
    obtain ⟨a,b,w⟩ := hint g h
    exact ⟨a,b,by simpa only [calcEq,clean,observe] using w.symm⟩
  · exact fun s i r plus j => (seg _ _ _).mpr (((hs s).1.1 i).2.2.2.2 r plus j)
  · intro s e j
    change segment d j (if (d.branch e).online then (v.state s).branchSlack e j else 0)
    split
    · rename_i he
      exact (seg _ _ _).mpr ((hs s).1.2.2 e he j)
    · exact ⟨⟨le_rfl,fun _ => div_nonneg (by norm_num) hp.le⟩,fun _ => div_nonneg (by norm_num) hp.le⟩
  · intro s i
    obtain ⟨a,b,c,m,_⟩ := (hs s).1.1 i
    simp only [shunt,postEq]
    exact ⟨⟨a,b⟩,c,m⟩
  · intro s g he
    have gp := gg s g
    dsimp only at gp
    rw [if_pos ((gen _ _ _).mp he)] at gp
    exact ⟨⟨gp.1,gp.2.1⟩,gp.2.2⟩
  · intro s g he
    have gp := gg s g
    dsimp only at gp
    rw [if_neg (mt (gen _ _ _).mpr he)] at gp
    exact gp
  · rintro s e t ⟨_,he⟩
    have hf := hx s e t
    rw [Bool.eq_false_iff.mpr he] at hf
    exact hf
  · rintro s e t ⟨_,he⟩
    have hf := hx s e t
    rw [he] at hf
    exact hf
  · exact fun s i => (balance (physicalGood d v s)).mpr (hs s).2.2 i false
  · exact fun s i => (balance (physicalGood d v s)).mpr (hs s).2.2 i true
  · intro s e t he
    have hr := (ratings (physicalGood d v s)).mpr (hs s).2.1 e t he
    simpa only [rating,clean,he.1,if_true] using hr
  · rintro k g ⟨he,ha⟩
    have hr := (hresp k g ((gen _ _ _).mp he)).1
    rw [if_neg (mt (area _ _ _).mpr ha)] at hr
    exact hr
  · rintro k g ⟨he,ha⟩
    have hr := (hresp k g ((gen _ _ _).mp he)).1
    rw [if_pos ((area _ _ _).mp ha)] at hr
    exact (sat _ _ _ _).mpr hr
  · intro k g he
    exact (sat _ _ _ _).mpr (hresp k g ((gen _ _ _).mp he)).2


def tariff (j : Fin 3) : ℝ := if j.val=0 then 1000 else if j.val=1 then 5000 else 1000000

def surcharge (d : Input p) (v : Run p) (s : C p) :=
  ∑ j : Fin 3, d.base*tariff j *
    ((∑ i, ∑ r, ∑ t, (v.state s).busSlack i r t j) +
      ∑ e, if activeE d s e then (v.state s).branchSlack e j else 0)
def score (d : Input p) (v : Run p) :=
  (∑ g, if (d.gen g).online then ∑ h, v.weights g h * d.sampleCost g h else 0) +
    (∑ s, if post s then surcharge d v s / p.contingencies else surcharge d v s) / 2

lemma paid (d : Input p) (x : Wire p) :
    (submitted p).value d x = score d (decode x) := rfl
lemma penalty (d : Input p) (v : Run p) (s : C p) :
    surcharge d v s = refpenalty d s (v.state s) := by
  have c (j : Fin 3) : tariff j = refunitCost j := by
    change _ = if j=0 then 1000 else if j=1 then 5000 else 1000000
    simp only [tariff,Fin.ext_iff]
    rfl
  have e (i : I p) (j : Fin 3) :
    (∑ r, ∑ t, (v.state s).busSlack i r t j) =
      (v.state s).busSlack i true true j + (v.state s).busSlack i true false j +
      (v.state s).busSlack i false true j + (v.state s).busSlack i false false j := by
    simp only [sumBool]
    ring
  simp only [surcharge,c,e,line,mul_comm d.base]
  rfl
lemma value (d : Input p) (v : Run p) :
    score d v = (gold p).value d v := by
  have h (g : G p) (j : Fin (p.samples g)) :
      v.weights g j*d.sampleCost g j = d.sampleCost g j*v.weights g j := mul_comm _ _
  simp only [score,penalty,h,Fintype.sum_option,postEq,Option.isSome_none,Option.isSome_some,if_true,
    Bool.false_eq_true,if_false]
  rw [← Finset.sum_div]
  change _ = (∑ g, if (d.gen g).online then ∑ j,d.sampleCost g j * v.weights g j else 0) +
    (refpenalty d none (v.state none))/2 +
    (∑ k : K p, refpenalty d (some k) (v.state (some k)))/(2*p.contingencies)
  ring
lemma cleanScore (d : Input p) (v : Run p) :
    score d (clean d v) = score d v := by
  have h (s : C p) : surcharge d (clean d v) s = surcharge d v s := by
    have he (e : E p) (j : Fin 3) :
        (if activeE d s e then ((clean d v).state s).branchSlack e j else 0) =
        (if activeE d s e then (v.state s).branchSlack e j else 0) := by
      by_cases hb : (d.branch e).online = true <;> simp [clean,activeE,hb]
    simp only [surcharge,he]
    rfl
  simp only [score,h]
  rfl


def repaired (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with feasible := fun d x => faithful d x }
def encode (d : Input p) (v : Run p) : Wire p :=
  (observe v,fun s => (v.state s).voltage,fun s => (v.state s).angle,fun s => (v.state s).active,
    fun s => (v.state s).reactive,v.delta,physical d v,
    (fun g n => if h : n < p.samples g then v.weights g ⟨n,h⟩ else 0),
    (fun s => (v.state s).busSlack),fun s => (v.state s).branchSlack)
lemma decoded (d : Input p) (v : Run p) : decode (encode d v) = v := by
  have he : (fun (g : G p) (n : Fin (p.samples g)) =>
      if h : n.val < p.samples g then v.weights g ⟨n.val,h⟩ else 0) = v.weights := by
    funext g n
    rw [dif_pos n.isLt]
  exact congrArg (fun w => Run.mk v.state v.delta w) he
lemma labelled (p : GParam) :
    (submitted p) = { repaired p with feasible := fun d x => rows true d (decode x) x.1 (meter x) } := rfl
end GridAC
open GridAC

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (repaired p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=repaired p) rfl
  · intro d hd v hv
    let x := encode d (clean d v)
    refine ⟨x,?_,rfl,?_⟩
    · change rows false d (decode (encode d (clean d v))) x.1 (meter x)
      rw [decoded]
      exact restore hd hv
    · change (submitted p).value d (encode d (clean d v)) = _
      rw [paid,decoded,cleanScore,value]
  · intro d _ x hx
    have h : rows false d (decode x) x.1 (meter x) := hx
    have ho : observe (decode x) = x.1 := reading h rfl
    rw [← ho] at h
    exact ⟨decode x,extract h,ho,((paid d x).trans (value d _)).symm⟩
end
#print axioms GridAC.labelled
#print axioms GridAC.verbatim
#print axioms effective

#check effective

#check GridAC.labelled
#check GridAC.verbatim
#check effective
