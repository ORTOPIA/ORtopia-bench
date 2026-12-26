import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- P0464. Compare the selected finite epigraph (9)-(10) alone, not physical
   recourse (2) as an additional constraint (ref lines 383-387,435-437).
   Nodes and levels both indexed by Bool. Single arc false -> true, one good.
   f=S=s=v=c^a=c^t=Vhat=1; c^p=2; c^u=c^h=0. Intervals for d,rho,M,V
   and their means and mean q all [0,0] / 0 (law concentrated at all zeros).
   The optional restriction sum q <= 1 is NOT in (9b) (ref 135-146).
   beta, Gamma bounds [0,0]. Both arc lower coefficients are zero:
   c^t=1>c^h+c^u=0 and the destination coefficient is free (ref 367-381).
   The Chinese prompt imposes an extra nonnegative min-capacity test.
   The witness separates the text of that prompt from the selected reference. -/
namespace Audit464

abbrev Pair := Bool → Bool → ℝ
def binary (b : ℝ) := b = 0 ∨ b = 1
def joint (w a q : ℝ) := 0 ≤ w ∧ w ≤ q ∧ w ≤ a ∧ a + q - 1 ≤ w
-- C.3a,c,e,f,h,i,k,l,n, specialized at both bounds 0.
def prod (w q x : ℝ) :=
  q * 0 ≤ w ∧ x + 0 * (q - 1) ≤ w ∧ w ≤ q * 0 ∧ w ≤ x + 0 * (q - 1)

structure Inner where
  beta : Bool → ℝ
  gamma : Bool → ℝ
  psi : ℝ
  phi : ℝ
  q : Pair
  a : Pair
  theta : Pair
  kappa : Pair
  k : Pair
  ap : Pair
  h : Pair
  tp : Pair
  g : Pair
  f : Pair
  kp : Pair
  pi : Pair
  r : Bool → ℝ
  eta : Bool → ℝ
  rp : Bool → ℝ
  u : Bool → ℝ
  varpi : Bool → ℝ
  b : Bool → ℝ
  v : Bool → ℝ

def inner (x : Inner) : Prop :=
  (-x.beta false + x.beta true + x.psi + x.phi ≤ 1 ∧
   x.psi ≤ 0 ∧ x.phi ≤ 0 ∧ ∀ i, x.beta i + x.gamma i ≤ 2 ∧
   0 ≤ x.beta i ∧ x.beta i ≤ 0 ∧ x.gamma i ≤ 0) ∧
  (∀ i l, binary (x.q i l) ∧ binary (x.a i l) ∧ binary (x.theta i l) ∧
    binary (x.kappa i l) ∧ prod (x.k i l) (x.q i l) (x.beta i) ∧
    joint (x.ap i l) (x.a i l) (x.q i l) ∧ prod (x.h i l) (x.ap i l) (x.beta i) ∧
    joint (x.tp i l) (x.theta i l) (x.q i l) ∧ prod (x.g i l) (x.tp i l) (x.beta i) ∧
    prod (x.f i l) (x.q i l) (x.gamma i) ∧ joint (x.kp i l) (x.kappa i l) (x.q i l) ∧
    prod (x.pi i l) (x.kp i l) (x.gamma i)) ∧
  (∀ l, binary (x.r l) ∧ prod (x.eta l) (x.q false l) x.psi ∧
    joint (x.rp l) (x.r l) (x.q false l) ∧ prod (x.u l) (x.rp l) x.psi ∧
    prod (x.varpi l) (x.q true l) x.phi ∧ joint (x.b l) (x.r l) (x.q true l) ∧
    prod (x.v l) (x.b l) x.phi)

def zeroInner : Inner :=
  ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
lemma attained : inner zeroInner := by
  norm_num [inner,zeroInner,binary,prod,joint]

-- (9a) after vanishing widths and lower endpoints. Only z,lambda and
-- the nominal terms survive. All other moment terms (10a) are zero too.
def rev (x : Inner) (z : Bool → ℝ) (lam : Pair) (i : Bool) :=
  z i * (x.k i false + x.k i true - x.beta i) -
   (x.q i false * lam i false + x.q i true * lam i true)
def amount (x : Inner) (z : Bool → ℝ) (lam : Pair) :=
  rev x z lam false + rev x z lam true +
  (x.psi - (x.eta false + x.eta true))*1 + (x.phi - (x.varpi false + x.varpi true))*1

lemma prod0 {w q x : ℝ} (h : prod w q x) : w = 0 ∧ x = 0 := by
  simp only [prod,mul_zero,zero_mul,add_zero] at h
  exact ⟨le_antisymm h.2.2.1 h.1, le_antisymm
    (le_trans h.2.1 h.2.2.1) (le_trans h.1 h.2.2.2)⟩

theorem nominal_zero (x : Inner) (hx : inner x) : amount x 0 0 = 0 := by
  have e := fun l => prod0 (hx.2.2 l).2.1
  have w := fun l => prod0 (hx.2.2 l).2.2.2.2.1
  simp [amount,rev,(e false).1,(e true).1,(e false).2,(w false).1,(w true).1,(w false).2]

def feasible10 (o z : Bool → ℝ) (lam : Pair) (delta : ℝ) :=
  (∀ i, binary (o i) ∧ 0 ≤ z i ∧ z i ≤ o i) ∧
  (∀ x, inner x → amount x z lam ≤ delta)

theorem ref10_opt :
    feasible10 0 0 0 0 ∧
    (∃ x, inner x ∧ amount x 0 0 = 0) ∧
    (∀ o z lam delta, feasible10 o z lam delta →
      0 ≤ o false + o true + z false + z true + delta) := by
  refine ⟨⟨by simp [binary],fun x h => (nominal_zero x h).le⟩,
    ⟨zeroInner,attained,nominal_zero zeroInner attained⟩,?_⟩
  intro o z lam d h
  have hd := h.2 zeroInner attained
  simp [amount,rev,zeroInner] at hd
  have hf := (h.1 false).2
  have ht := (h.1 true).2
  linarith [hf.1,hf.2,ht.1,ht.2]

noncomputable def minCap : ℝ := 1 + min 0 (0 - 1) + min 0 (0 - 1)
theorem ref10_vs_original :
    feasible10 0 0 0 0 ∧ ¬ (0 ≤ minCap) ∧
    ¬ ∃ flow : ℝ, 0 ≤ flow ∧ flow ≤ 1 * 0 + 1 * 0 + 1 * (1 - (1 + 1)) := by
  refine ⟨ref10_opt.1,by norm_num [minCap,min_def],?_⟩
  rintro ⟨flow,h,g⟩
  linarith
end Audit464
#print axioms Audit464.ref10_opt
#print axioms Audit464.ref10_vs_original
