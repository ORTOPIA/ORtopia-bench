import Init
namespace Audit56
-- Scalars are continuous in the intended interpretation R = real numbers.
-- Complex entries are pairs (real part, imaginary part); no real-matrix restriction.
variable {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Sub R] [Mul R] [Div R] [LE R]
def sum : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => sum n (fun i => f i.castSucc) + f (Fin.last n)
abbrev Mat (R : Type) (d : Nat) := Fin d → Fin d → R × R
def cp (a b : R × R) : R × R := (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
def times {d : Nat} (a b : Mat R d) : Mat R d := fun i j =>
  (sum d (fun k => (cp (a i k) (b k j)).1), sum d (fun k => (cp (a i k) (b k j)).2))
def dagger {d : Nat} (a : Mat R d) : Mat R d := fun i j => ((a j i).1, 0-(a j i).2)
def trMod {d : Nat} (sqrt : R → R) (a : Mat R d) : R :=
  let re := sum d (fun k => (a k k).1)
  let im := sum d (fun k => (a k k).2)
  sqrt (re*re+im*im)
structure Data (R : Type) (d J S : Nat) where
  drift : Mat R d
  channel : Fin J → Mat R d
  init : Mat R d
  target : Mat R d
  driftPert : Fin S → Nat → R
  pert : Fin S → Fin J → Nat → R
  prob : Fin S → R
  dt : R
  tail : R
  weight : R
  penalty : R
  dimScalar : R
structure Point (R : Type) (d J S : Nat) where
  u : Fin J → Nat → R
  h : Fin S → Nat → Mat R d
  x : Fin S → Nat → Mat R d
  loss : Fin S → R
  threshold : R
  excess : Fin S → R
  risk : R
variable {d J S : Nat}
def hamiltonian (D : Data R d J S) (u : Fin J → Nat → R) (s : Fin S) (k : Nat) : Mat R d :=
  fun i j =>
    let c := fun a => (1+D.pert s a k)*u a k
    ((1+D.driftPert s k)*(D.drift i j).1 + sum J (fun a => c a * (D.channel a i j).1),
     (1+D.driftPert s k)*(D.drift i j).2 + sum J (fun a => c a * (D.channel a i j).2))
-- Real and imaginary parts of I - i*dt*H.
def kernel (dt : R) (h : Mat R d) : Mat R d := fun i j =>
  ((if i=j then 1 else 0)+dt*(h i j).2, 0-dt*(h i j).1)
def candidate (T : Nat) (sqrt : R → R) (D : Data R d J S) (x : Point R d J S) : Prop :=
  (∀ j k, k<T → 0 ≤ x.u j k ∧ x.u j k ≤ 1) ∧
  (∀ s k, k<T → x.h s k = hamiltonian D x.u s k) ∧
  (∀ s, x.x s 0 = D.init) ∧
  (∀ s k, k<T → x.x s (k+1) = times (kernel D.dt (x.h s k)) (x.x s k)) ∧
  (∀ s, x.loss s = 1-trMod sqrt (times (dagger D.target) (x.x s T))/D.dimScalar) ∧
  (∀ s, 0 ≤ x.excess s ∧ x.loss s-x.threshold ≤ x.excess s) ∧
  x.risk = x.threshold+sum S (fun s => D.prob s*x.excess s)/D.tail
def reference (T : Nat) (sqrt : R → R) (D : Data R d J S) (x : Point R d J S) : Prop :=
  (∀ s k, k<T → x.h s k = hamiltonian D x.u s k) ∧
  (∀ s k, k<T → x.x s (k+1) = times (kernel D.dt (x.h s k)) (x.x s k)) ∧
  (∀ s, x.x s 0 = D.init) ∧
  (∀ s, x.loss s = 1-trMod sqrt (times (dagger D.target) (x.x s T))/D.dimScalar) ∧
  (∀ s, x.loss s-x.threshold ≤ x.excess s ∧ 0 ≤ x.excess s) ∧
  x.risk = x.threshold+(1/D.tail)*sum S (fun s => D.prob s*x.excess s) ∧
  (∀ j k, k<T → 0 ≤ x.u j k ∧ x.u j k ≤ 1)
theorem feasible_iff (T : Nat) (sqrt : R → R) (D : Data R d J S) (x : Point R d J S)
    (divlaw : ∀ z : R, z/D.tail = (1/D.tail)*z) :
    candidate T sqrt D x ↔ reference T sqrt D x := by
  constructor
  · rintro ⟨bound,h,init,step,loss,extra,risk⟩
    exact ⟨h,step,init,loss,fun s => ⟨(extra s).2,(extra s).1⟩,
      risk.trans (congrArg (fun z => x.threshold+z) (divlaw _)),bound⟩
  · rintro ⟨h,step,init,loss,extra,risk,bound⟩
    exact ⟨bound,h,init,step,loss,fun s => ⟨(extra s).2,(extra s).1⟩,
      risk.trans (congrArg (fun z => x.threshold+z) (divlaw _).symm)⟩
def fee (T : Nat) (u : Fin J → Nat → R) :=
  sum T (fun k => let δ := sum J (fun j => u j k.val)-1; δ*δ)
def refCost (T : Nat) (D : Data R d J S) (x : Point R d J S) :=
  D.weight*sum S (fun s => D.prob s*x.loss s)+(1-D.weight)*x.risk+D.penalty*fee T x.u
def candCost (T : Nat) (D : Data R d J S) (x : Point R d J S) :=
  D.weight*sum S (fun s => D.prob s*x.loss s)+(1-D.weight)*x.risk+
    D.penalty*sum T (fun k => (sum J (fun j => x.u j k.val)-1)*(sum J (fun j => x.u j k.val)-1))
theorem costs_iff (T : Nat) (sqrt : R → R) (D : Data R d J S)
    (divlaw : ∀ z : R, z/D.tail = (1/D.tail)*z) (v : R) :
    (∃ x, candidate T sqrt D x ∧ candCost T D x = v) ↔
    (∃ x, reference T sqrt D x ∧ refCost T D x = v) := by
  constructor <;> rintro ⟨x,h,e⟩
  · exact ⟨x,(feasible_iff T sqrt D x divlaw).1 h,e⟩
  · exact ⟨x,(feasible_iff T sqrt D x divlaw).2 h,e⟩
-- Determinism of state auxiliaries on the time horizon for a common control.
theorem state_unique (T : Nat) (sqrt : R → R) (D : Data R d J S) (x y : Point R d J S)
    (hx : candidate T sqrt D x) (hy : candidate T sqrt D y) (hu : x.u = y.u) :
    ∀ k, k ≤ T → ∀ s, x.x s k = y.x s k := by
  obtain ⟨_,hxH,hx0,hxStep,_⟩ := hx
  obtain ⟨_,hyH,hy0,hyStep,_⟩ := hy
  intro k
  induction k with
  | zero => exact fun _ s => (hx0 s).trans (hy0 s).symm
  | succ k ih =>
    intro hk s
    have hlt : k<T := hk
    rw [hxStep s k hlt, hyStep s k hlt, hxH s k hlt, hyH s k hlt, hu,
      ih (Nat.le_of_lt hlt) s]
end Audit56
