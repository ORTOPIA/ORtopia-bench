import Init
namespace Audit74
-- R denotes the ambient real scalar with its usual arithmetic and sqrt.
-- The proof is parametric, so it needs no construction of the real numbers.
variable {R : Type} [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 4]
  [Add R] [Mul R] [Sub R] [Div R] [LE R]
def total [Add R] [OfNat R 0] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => total n (fun i => f i.castSucc) + f (Fin.last n)
abbrev Vec (R : Type) (n : Nat) := Fin n → R
structure Data (R : Type) (n d m : Nat) where
  obs : Fin n → Vec R d
  returns : Fin n → Vec R m
  query : Vec R d
  allowed : Vec R m → Prop
  rangeB : R → Prop
  rho : R
  eps : R
  eta : R
structure Choice (R : Type) (n m : Nat) where
  a : Vec R m
  b : R
  lam : R
  v : R
  eval : Fin n → R
  link : Fin n → R
  w : R
variable {n d m : Nat}
def sq (s : R) := s*s
def dot (a b : Vec R m) := total m (fun j => a j * b j)
def dist2 (a b : Vec R d) := total d (fun j => sq (a j-b j))
def cone (sqrt : R → R) (a : Vec R m) (v : R) := sqrt (total m (fun j => sq (a j)) + sq v)
def candidate (sqrt : R → R) (D : Data R n d m) (x : Choice R n m) : Prop :=
  (D.allowed x.a ∧ D.rangeB x.b ∧ 0 ≤ x.lam ∧ (∀ i, 0 ≤ x.eval i ∧ 0 ≤ x.link i) ∧
    0 ≤ x.w ∧ x.w ≤ 1) ∧
  cone sqrt (fun j => 2*x.a j) (1-x.w-D.eps*x.lam) ≤ 1-x.w+D.eps*x.lam ∧
  (∀ i, x.link i = D.eps*x.eval i + D.eps*dist2 D.query (D.obs i)*x.lam +
    D.eps*x.v + sq D.eta/4 + D.eta*x.b) ∧
  (∀ i, sqrt (sq (2*dot (D.returns i) x.a-2*x.b-D.eta) + sq (x.link i-x.w)) ≤ x.link i+x.w)
def reference (sqrt : R → R) (D : Data R n d m) (x : Choice R n m) : Prop :=
  D.allowed x.a ∧ D.rangeB x.b ∧ 0 ≤ x.lam ∧ (∀ i, 0 ≤ x.eval i ∧ 0 ≤ x.link i) ∧
  0 ≤ x.w ∧ x.w ≤ 1 ∧
  sqrt (total m (fun j => sq (2*x.a j)) + sq (1-x.w-D.eps*x.lam)) ≤ 1-x.w+D.eps*x.lam ∧
  (∀ i, x.link i = D.eps*x.eval i + D.eps*(sq (sqrt (dist2 D.query (D.obs i))))*x.lam +
    D.eps*x.v + ((1/4)*sq D.eta) + D.eta*x.b) ∧
  (∀ i, sqrt (sq (2*total m (fun j => D.returns i j*x.a j)-2*x.b-D.eta) +
    sq (x.link i-x.w)) ≤ x.link i+x.w)
-- Only two real-arithmetic facts bridge the literal presentations:
-- sqrt of a sum of squares squares back to that sum, and division by four.
theorem feasible_iff (sqrt : R → R) (D : Data R n d m) (x : Choice R n m)
    (hd : ∀ a b : Vec R d, sq (sqrt (dist2 a b)) = dist2 a b)
    (hq : ∀ z : R, (1/4)*z = z/4) :
    candidate sqrt D x ↔ reference sqrt D x := by
  simp only [candidate, reference, cone, dot, hd, hq, and_assoc]
-- N is supplied with its real interpretation by ofN (natural cast for reals).
def candidateCost (ofN : Nat → R) (D : Data R n d m) (x : Choice R n m) : R :=
  D.rho*x.lam+D.eps*x.v+(1/ofN n)*total n x.eval
def referenceCost (ofN : Nat → R) (D : Data R n d m) (x : Choice R n m) : R :=
  D.rho*x.lam+D.eps*x.v+(1/ofN n)*total n (fun i => x.eval i)
theorem costs_iff (sqrt : R → R) (ofN : Nat → R) (D : Data R n d m)
    (hd : ∀ a b : Vec R d, sq (sqrt (dist2 a b)) = dist2 a b)
    (hq : ∀ z : R, (1/4)*z = z/4) (v : R) :
    (∃ x, candidate sqrt D x ∧ candidateCost ofN D x = v) ↔
    (∃ x, reference sqrt D x ∧ referenceCost ofN D x = v) := by
  constructor <;> rintro ⟨x,h,e⟩
  · exact ⟨x,(feasible_iff sqrt D x hd hq).1 h,e⟩
  · exact ⟨x,(feasible_iff sqrt D x hd hq).2 h,e⟩
end Audit74
