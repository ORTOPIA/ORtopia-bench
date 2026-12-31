"""Transfer complex matrix recurrences from pairs of reals to Complex.

The projected plan retains a bounded control schedule. Extend it by zero
outside the horizon, reconstruct the generator and risk from their defining
equations and match the entire feasible graph in both directions.
"""
import re

from whole import solver_conic
from whole.open_helpers import TACTIC


IMPORTS = (*solver_conic.IMPORTS, "Mathlib.Data.Complex.Basic")


def _symbols(reference):
    raw = re.search(r"Raw := fun _ => ([A-Za-z]\w*)\.Point ℝ p.dim p.channels p.scenarios", reference)
    if not raw:
        return None
    ns = raw[1]
    root = re.search(re.escape(ns) + r"\.reference p.steps ([A-Za-z]\w*) \(data d\)", reference)
    if root and ns + ".refCost p.steps" in reference and ns + ".Mat ℝ p.dim" in reference:
        return ns, root[1]


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)" and "Complex" in compiled.get("raw_type", "")
            and "Real.sqrt" in compiled.get("feasible", "") and bool(_symbols(reference)))


def source(reference, compiled):
    archive, root = _symbols(reference)
    return (TACTIC + solver_conic.SCALAR_ROOT
            + _SOURCE.replace("@archive@", archive).replace("@root@", root))


_SOURCE = """open scoped BigOperators
private def toZ (v : ℝ × ℝ) : ℂ := ⟨v.1,v.2⟩
private def fromZ (z : ℂ) : ℝ × ℝ := (z.re,z.im)

private theorem auditSum (n : ℕ) (f : Fin n → ℝ) :
    @archive@.sum n f = ∑ i, f i := by
  induction n with
  | zero => simp [@archive@.sum]
  | succ n ih => rw [@archive@.sum, Fin.sum_univ_castSucc, ih]

private theorem pairMul (x y : ℝ × ℝ) :
    toZ (@archive@.cp x y) = toZ x * toZ y := by
  apply Complex.ext <;> simp [toZ, @archive@.cp, Complex.mul_re, Complex.mul_im, add_comm]

private theorem liftEq (a b : ℝ × ℝ) : toZ a = toZ b ↔ a = b := by
  constructor
  · exact fun h => congrArg fromZ h
  · exact congrArg toZ

private theorem pairSum (n : ℕ) (f : Fin n → ℝ × ℝ) :
    toZ (@archive@.sum n (fun i => (f i).1), @archive@.sum n (fun i => (f i).2)) =
      ∑ i, toZ (f i) := by
  induction n with
  | zero =>
    simp [@archive@.sum]; rfl
  | succ n ih =>
    rw [@archive@.sum, @archive@.sum, Fin.sum_univ_castSucc, ← ih (fun i => f i.castSucc)]
    rfl

private theorem liftTimes {n : ℕ} (a b : @archive@.Mat ℝ n) (i j : Fin n) :
    toZ (@archive@.times a b i j) = ∑ k, toZ (a i k) * toZ (b k j) := by
  unfold @archive@.times
  rw [pairSum n (fun k => @archive@.cp (a i k) (b k j))]
  simp only [pairMul]

private theorem traceLength {n : ℕ} (a : @archive@.Mat ℝ n) :
    @archive@.trMod Real.sqrt a = Real.sqrt ((∑ k, toZ (a k k)).re^2 + (∑ k, toZ (a k k)).im^2) := by
  rw [← pairSum n (fun k => a k k), sq, sq]
  rfl

private theorem liftKernel {n : ℕ} (h : @archive@.Mat ℝ n) (dt : ℝ) (i j : Fin n) :
    toZ (@archive@.kernel dt h i j) =
      (if i = j then Complex.mk 1 0 else Complex.mk 0 0) - Complex.mk 0 dt * toZ (h i j) := by
  by_cases he : i = j <;> apply Complex.ext <;>
    simp [toZ, @archive@.kernel, he, Complex.mul_re, Complex.mul_im]
private theorem pairScale (u : ℝ) (a : ℝ × ℝ) :
    toZ (u * a.1, u * a.2) = (Complex.mk u 0) * toZ a := by
  apply Complex.ext <;> simp [toZ, Complex.mul_re, Complex.mul_im]

private theorem liftH {n J S : ℕ} (d : @archive@.Data ℝ n J S) (u : Fin J → ℕ → ℝ)
    (s : Fin S) (k : ℕ) (i j : Fin n) :
    toZ (@archive@.hamiltonian d u s k i j) =
    Complex.mk (1 + d.driftPert s k) 0 * toZ (d.drift i j) +
    ∑ a, Complex.mk (u a k * (1 + d.pert s a k)) 0 * toZ (d.channel a i j) := by
  let c := fun a => (1+d.pert s a k)*u a k
  let v := fun a => (c a * (d.channel a i j).1,c a * (d.channel a i j).2)
  have he (a) : toZ (v a) =
      Complex.mk (u a k * (1 + d.pert s a k)) 0 * toZ (d.channel a i j) := by
    rw [mul_comm (u a k)]
    exact pairScale _ _
  simp_rw [← he]
  rw [← pairSum J v, ← pairScale]
  rfl

private theorem liftDagger {n : ℕ} (a : @archive@.Mat ℝ n) (i j : Fin n) :
    toZ (@archive@.dagger a i j) = Complex.mk (a j i).1 (-(a j i).2) := by
  simp [@archive@.dagger, toZ]

private def pad {n : ℕ} (f : Fin n → ℝ) (k : ℕ) :=
  if h : k < n then f ⟨k,h⟩ else 0

private def datum (p : GParam) (d : GInput p) : @archive@.Data ℝ p.dim p.channels p.scenarios :=
  ⟨d.drift, d.channel, d.initial, d.target, fun s => pad (d.driftNoise s),
   fun s j => pad (d.noise s j), d.probability, d.dt, d.tail, d.weight, d.penalty, (p.dim : ℝ)⟩

private abbrev Raw (p : GParam) := @archive@.Point ℝ p.dim p.channels p.scenarios

private def risk (p : GParam) (d : GInput p) (y : ℝ) (e : Fin p.scenarios → ℝ) : ℝ :=
  y + (1/d.tail)*@archive@.sum p.scenarios (fun s => d.probability s * e s)

private def proj (p : GParam) (x : Raw p) :=
  ((fun j (k : Fin p.steps) => x.u j k.val), x.threshold,x.excess,
    (fun s (k : Fin (p.steps+1)) i j => toZ (x.x s k.val i j)),x.loss)

private def lift (p : GParam) (d : GInput p)
    (v : GPlan p) (q : ℝ) (e : Fin p.scenarios → ℝ)
    (a : Fin p.scenarios → Fin (p.steps+1) → Fin p.dim → Fin p.dim → ℂ)
    (b : Fin p.scenarios → ℝ) : Raw p :=
  let u := fun j => pad (v j)
  ⟨u, @archive@.hamiltonian (datum p d) u,
   (fun s k i j => if h : k < p.steps+1 then fromZ (a s ⟨k,h⟩ i j) else (0,0)),
   b, q, e, risk p d q e⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1900000 =>
    apply Pilot.Finding.equivalent
    intro p
    -- Keep submitted equations as explicit tactic goals, so a failed
    -- transfer rolls back without term elaboration recovering an error.
    refine (fun bridge : (∀ (d : GInput p) (x : Raw p),
        (∀ s k, k < p.steps → x.h s k = @archive@.hamiltonian (datum p d) x.u s k) →
        x.risk = risk p d x.threshold x.excess →
        ((gold p).feasible d x ↔ (submitted p).feasible d (proj p x)) ∧
        (gold p).value d x = (submitted p).value d (proj p x)) => ?_) ?rows
    case rows =>
      intro d x hh hr
      constructor
      · dsimp only [gold, WholeReference.model, submitted, proj]
        ortopia_open hh [@root@]
        have he : (fun v : ℝ => if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0) =
            Real.sqrt := by funext v; exact scalarRoot v
        rw [he]
        change @archive@.reference p.steps Real.sqrt (datum p d) x ↔ _
        constructor
        · rintro ⟨_,step,init,loss,excess,_,bound⟩
          refine ⟨fun j k => bound j k.val k.isLt, ?_, ?_, ?_, fun s => (excess s).2, fun s => (excess s).1⟩
          · intro s i j
            exact congrArg (fun a => toZ (a i j)) (init s)
          · intro s k i j
            rw [Fin.val_succ, step s k.val k.isLt, hh s k.val k.isLt, liftTimes]
            simp only [liftKernel, liftH, datum, pad, dif_pos k.isLt, Fin.eta]
            rfl
          · intro s
            rw [loss,traceLength]
            simp only [liftTimes,liftDagger,datum,Fin.val_last]
        · rintro ⟨bound,init,step,loss,positive,excess⟩
          refine ⟨hh, ?_, ?_, ?_, fun s => ⟨excess s,positive s⟩,hr,fun j k hk => bound j ⟨k,hk⟩⟩
          · intro s k hk
            funext i j
            apply (liftEq _ _).mp
            rw [hh s k hk, liftTimes]
            simp only [liftKernel, liftH, datum, pad, dif_pos hk]
            exact step s ⟨k,hk⟩ i j
          · intro s
            funext i j
            exact (liftEq _ _).mp (init s i j)
          · intro s
            rw [traceLength]
            simp only [liftTimes,liftDagger,datum]
            exact loss s
      · simp only [gold, WholeReference.model, submitted, proj, @archive@.refCost, @archive@.fee,
                    hr, risk, auditSum, sq]
        rfl
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals intro d hd x hx
    · have ha : @archive@.reference p.steps _ (datum p d) x := hx
      obtain ⟨iff,val⟩ := bridge d x ha.1 ha.2.2.2.2.2.1
      exact ⟨proj p x, iff.mp hx,rfl,val.symm⟩
    · rcases x with ⟨v,q,e,a,b⟩
      let y := lift p d v q e a b
      have py : proj p y = (v,q,e,a,b) := by
        simp [proj,y,lift,pad,toZ,fromZ]
      obtain ⟨iff,val⟩ := bridge d y (fun _ _ _ => rfl) rfl
      rw [py] at iff val
      exact ⟨y,iff.mpr hx,congrArg Prod.fst py,val⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
