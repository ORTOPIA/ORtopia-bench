import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  extraHistories : Nat
  vehicles : Nat
  passengers : Nat
  extraDepth : Nat
abbrev H (p : Parameter) := Fin (p.extraHistories+1)
abbrev V (p : Parameter) := Fin p.vehicles
abbrev Person (p : Parameter) := Fin p.passengers
abbrev Point := ℝ × ℝ
abbrev Stop (p : Parameter) := Person p × Bool -- true for pickup
structure Anchor (p : Parameter) where
  position : Point
  aboard : Finset (Person p)
  pending : List (Stop p)
structure Input (p : Parameter) where
  parent : H p → Option (H p)
  depth : H p → Nat
  issue : H p → ℝ
  probability : H p → ℝ
  request : H p → Person p
  location : H p → Person p → Bool → Point
  capacity : V p → Nat
  initial : V p → Anchor p
  oldStops : V p → List (Stop p)
  oldClock : (v : V p) → Fin ((oldStops v).length+1) → ℝ
  oldLoad : (v : V p) → Fin ((oldStops v).length+1) → Nat
  travel : H p → V p → Anchor p → Nat → Point → Point → ℝ
  service : H p → V p → Anchor p → Nat → Stop p → ℝ
  motion : H p → V p → Anchor p → Nat → Point → Point → ℝ → Point
structure Plan (p : Parameter) where
  vehicle : H p → V p
  pickRank : H p → Nat -- one based
  dropRank : H p → Nat -- one based
structure Decision (p : Parameter) extends Plan p where
  before : H p → V p → Anchor p
  issued : H p → V p → List (Stop p)
abbrev Value (_ : Parameter) := ℝ

def afterStop {p : Parameter} (board : Finset (Person p)) (s : Stop p) :=
  if s.2 then insert s.1 board else board.erase s.1
def legal {p : Parameter} (capacity : Nat) : Finset (Person p) → List (Stop p) → Prop
  | board, [] => board = ∅
  | board, s::rest => board.card ≤ capacity ∧ (if s.2 then s.1 ∉ board else s.1 ∈ board) ∧
      legal capacity (afterStop board s) rest

def advance {p : Parameter} (d : Input p) (h : H p) (v : V p) (issued : Anchor p) :
    Nat → Point → Finset (Person p) → List (Stop p) → ℝ → Anchor p
  | _, pos, board, [], _ => ⟨pos,board,[]⟩
  | i, pos, board, s::rest, remaining =>
    let dest := d.location h s.1 s.2
    let drive := d.travel h v issued i pos dest
    let total := drive + d.service h v issued i s
    if total ≤ remaining then advance d h v issued (i+1) dest (afterStop board s) rest (remaining-total)
    else if remaining < drive then ⟨d.motion h v issued i pos dest remaining, board, s::rest⟩
    else ⟨dest,board,s::rest⟩
def charge {p : Parameter} (d : Input p) (h : H p) (v : V p) (issued : Anchor p) :
    Nat → Point → Finset (Person p) → ℝ → List (Stop p) → ℝ
  | _, _, _, _, [] => 0
  | i, pos, board, elapsed, s::rest =>
    let dest := d.location h s.1 s.2
    let leg := d.travel h v issued i pos dest + d.service h v issued i s
    let leave := elapsed+leg
    (board.card:ℝ)*leg + (if s.2 then leave else 0) +
      charge d h v issued (i+1) dest (afterStop board s) leave rest
def inserted {p : Parameter} (prior : List (Stop p)) (i j : Nat) (l : Person p) :=
  let x := prior.take (i-1) ++ [(l,true)] ++ prior.drop (i-1)
  x.take (j-1) ++ [(l,false)] ++ x.drop (j-1)

def path {p : Parameter} (d : Input p) : Nat → H p → List (H p)
  | 0,h => [h]
  | n+1,h => match d.parent h with
    | none => [h]
    | some a => path d n a ++ [h]
def tree {p : Parameter} (d : Input p) : Prop :=
  d.depth 0=0 ∧ d.parent 0=none ∧ d.probability 0=1 ∧
  ∀ h, d.depth h ≤ p.extraDepth ∧ 0 ≤ d.probability h ∧
    (h ≠ 0 → ∃ a, d.parent h=some a ∧ d.depth a+1=d.depth h ∧ d.issue a ≤ d.issue h) ∧
    (d.depth h < p.extraDepth → (∃ a, d.parent a=some h) ∧
      (∑ a, if d.parent a=some h then d.probability a else 0)=d.probability h) ∧
    ((path d p.extraDepth h).map d.request).Nodup
def states {p : Parameter} (d : Input p) (x : Decision p) (h : H p) (v : V p) : Prop :=
  let start := x.before h v
  (match d.parent h with
   | none => start = d.initial v
   | some a => let prev := x.before a v
               start = advance d a v {prev with pending := x.issued a v} 1 prev.position prev.aboard (x.issued a v) (d.issue h-d.issue a)) ∧
  (if v=x.vehicle h then
     1 ≤ x.pickRank h ∧ x.pickRank h < x.dropRank h ∧ x.dropRank h ≤ start.pending.length+2 ∧
       x.issued h v = inserted start.pending (x.pickRank h) (x.dropRank h) (d.request h)
   else x.issued h v=start.pending) ∧ legal (d.capacity v) start.aboard (x.issued h v)

def cost {p : Parameter} (d : Input p) (x : Decision p) (h : H p) := ∑ v,
  charge d h v {x.before h v with pending := x.issued h v} 1 (x.before h v).position (x.before h v).aboard 0 (x.issued h v)
def initialCost (flag : Bool) (persons : Nat) (start prev next : ℝ) :=
  (persons:ℝ)*(next-prev)+(if flag then next-start else 0)
def baseline {p : Parameter} (d : Input p) := ∑ v, ∑ k : Fin (d.oldStops v).length,
  initialCost ((d.oldStops v).get k).2 (d.oldLoad v k.castSucc) (d.oldClock v 0)
    (d.oldClock v k.castSucc) (d.oldClock v k.succ)
def domain {p : Parameter} (d : Input p) :=
  tree d ∧
    (∀ h v z i pos dest, 0 ≤ d.travel h v z i pos dest ∧
      (pos ≠ dest → 0 < d.travel h v z i pos dest) ∧
      (0 < d.travel h v z i pos dest → d.motion h v z i pos dest 0 = pos)) ∧
    (∀ h v z i s, 0 ≤ d.service h v z i s) ∧
    (∀ h a, d.parent h = some a → ∀ v b, v ≠ d.request h →
      (v ∈ (path d p.extraDepth a).map d.request ∨
         ∃ j t, (v,t) ∈ (d.initial j).pending) → d.location h v b = d.location a v b) ∧
    (∀ v, legal (d.capacity v) (d.initial v).aboard (d.initial v).pending ∧
      (∀ k, d.oldLoad v k ≤ d.capacity v) ∧
      d.oldLoad v (Fin.last _)=0 ∧
      (∀ k : Fin (d.oldStops v).length, d.oldClock v k.castSucc ≤ d.oldClock v k.succ ∧
        if ((d.oldStops v).get k).2 then d.oldLoad v k.succ=d.oldLoad v k.castSucc+1
        else d.oldLoad v k.succ+1=d.oldLoad v k.castSucc) ∧
      (∀ l b, ((d.initial v).pending.filter fun s => s=(l,b)).length ≤ 1)) ∧
    (∀ v w l, v ≠ w → (l ∈ (d.initial v).aboard ∨ ∃ b, (l,b) ∈ (d.initial v).pending) →
      l ∉ (d.initial w).aboard ∧ ∀ b, (l,b) ∉ (d.initial w).pending) ∧
    (∀ h v, d.request h ∉ (d.initial v).aboard ∧
      ∀ b, (d.request h,b) ∉ (d.initial v).pending ∧ (d.request h,b) ∉ d.oldStops v)
def history {p : Parameter} (d : Input p) (h : H p) :=
  (path d p.extraDepth h).map (fun a => (d.issue a,d.request a,
    d.location a (d.request a) true,d.location a (d.request a) false))
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := domain
  feasible := fun d x => (∀ h v, states d x h v) ∧
    ∀ h k, history d h = history d k →
      x.vehicle h=x.vehicle k ∧ x.pickRank h=x.pickRank k ∧ x.dropRank h=x.dropRank k
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ h, d.probability h*(cost d x h - match d.parent h with
    | none => baseline d
    | some a => cost d x a)
  sense := .min

end
end WholeReference
