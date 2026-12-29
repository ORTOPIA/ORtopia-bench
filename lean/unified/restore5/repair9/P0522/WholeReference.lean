import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0522 · 用各需求曲线与样本路径上的报价过程表示确定性策略。严格过去的需求相同则当期报价相同，过去报价已由需求历史确定。以 0 编码停售。给定完整曲线类、单位泊松过程、路径正则性、积分及概率算子。显式约束全信息确定性基准并最小化最坏相对遗憾。
structure Parameter where
  Curve : Type
  Omega : Type

structure Input (p : Parameter) where
  horizon : ℝ
  inventory : ℝ
  low : ℝ
  high : ℝ
  -- none = +infinity. some r = the actual finite shutoff quote.
  shutoff : Option ℝ
  maxRate : ℝ
  lowerK : ℝ
  upperK : ℝ
  minPeak : ℝ
  demand : (p.Curve → (ℝ → ℝ))
  poisson : (p.Omega → (ℝ → ℝ))
  cadlag : (ℝ → ((ℝ → ℝ) → Prop))
  measurable : (ℝ → ((ℝ → ℝ) → Prop))
  integral : (ℝ → ((ℝ → ℝ) → ℝ))
  stieltjes : (ℝ → ((ℝ → ℝ) → ((ℝ → ℝ) → ℝ)))
  almostSure : ((p.Omega → Prop) → Prop)
  expect : ((p.Omega → ℝ) → ℝ)
  benchmark : (p.Curve → ℝ)

-- 0 is a private numerical code for a distinct shutoff action only.
-- When the upper endpoint is itself the shutoff, it is already a legal quote.
def encodedQuote (low high : ℝ) (stop : Option ℝ) (q : ℝ) : Prop :=
  (low ≤ q ∧ q ≤ high) ∨ (q = 0 ∧ stop ≠ some high)

def decodeQuote (stop : Option ℝ) (q : ℝ) : Option ℝ :=
  if q = 0 then stop else some q

def validShutoff {p : Parameter} (d : Input p) : Prop :=
  match d.shutoff with
  | none => True
  | some q => d.high ≤ q ∧ ∀ c, d.demand c q = 0

structure Plan (p : Parameter) where
  post : (p.Curve → (p.Omega → (ℝ → ℝ)))

abbrev Value (_ : Parameter) := ℝ

def directModel (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    validShutoff d ∧
    (d.horizon > 0) ∧
    (d.inventory > 0) ∧
    (d.low > 0) ∧
    (d.low < d.high) ∧
    (d.maxRate > 0) ∧
    (d.lowerK > 0) ∧
    (d.lowerK ≤ d.upperK) ∧
    (d.minPeak > 0) ∧
    (∃ _v0 : p.Curve, True) ∧
    (∃ _v0 : p.Omega, True) ∧
    (∀ v0 : p.Curve, (∀ v1 : ℝ, (((d.low ≤ v1) ∧ (v1 ≤ d.high)) → (((d.demand v0 v1) ≥ 0) ∧ ((d.demand v0 v1) ≤ d.maxRate))))) ∧
    (∀ v0 : p.Curve, (∀ v1 : ℝ, (∀ v2 : ℝ, ((((d.low ≤ v1) ∧ (v1 ≤ d.high)) ∧ ((d.low ≤ v2) ∧ (v2 ≤ d.high)) ∧ (v1 ≤ v2)) → (((d.lowerK * (v2 - v1)) ≤ ((d.demand v0 v1) - (d.demand v0 v2))) ∧ (((d.demand v0 v1) - (d.demand v0 v2)) ≤ (d.upperK * (v2 - v1)))))))) ∧
    (∀ v0 : p.Curve, (∃ v1 : ℝ, (((d.low ≤ v1) ∧ (v1 ≤ d.high)) ∧ ((v1 * (d.demand v0 v1)) ≥ d.minPeak)))) ∧
    (∀ v0 : p.Curve, (∀ v1 : ℝ, (∀ v2 : ℝ, (∀ v3 : ℝ, ((((d.low ≤ v1) ∧ (v1 ≤ d.high)) ∧ ((d.low ≤ v2) ∧ (v2 ≤ d.high)) ∧ (0 ≤ v3) ∧ (v3 ≤ 1)) → (∃ v4 : ℝ, (((d.low ≤ v4) ∧ (v4 ≤ d.high)) ∧ ((d.demand v0 v4) = ((v3 * (d.demand v0 v1)) + ((1 - v3) * (d.demand v0 v2)))) ∧ ((v4 * (d.demand v0 v4)) ≥ (((v3 * v1) * (d.demand v0 v1)) + (((1 - v3) * v2) * (d.demand v0 v2))))))))))) ∧
    (∀ v0 : p.Omega, ((d.poisson v0 0) = 0)) ∧
    (∀ v0 : p.Curve, (((d.benchmark v0) > 0) ∧ ((d.benchmark v0) = (sSup (Set.range (fun v1 : (ℝ → ℝ) => (if ((d.measurable d.horizon v1) ∧ (∀ v2 : ℝ, (((0 ≤ v2) ∧ (v2 ≤ d.horizon)) → (encodedQuote d.low d.high d.shutoff (v1 v2)))) ∧ ((d.integral d.horizon (fun v2 : ℝ => (if ((v1 v2) = 0) then 0 else (d.demand v0 (v1 v2))))) ≤ d.inventory)) then (d.integral d.horizon (fun v2 : ℝ => ((v1 v2) * (if ((v1 v2) = 0) then 0 else (d.demand v0 (v1 v2)))))) else 0)))))))
  feasible := fun d x =>
    (∀ v0 : p.Curve, (∀ v1 : p.Omega, ((d.cadlag d.horizon (x.post v0 v1)) ∧ (∀ v2 : ℝ, (((0 ≤ v2) ∧ (v2 ≤ d.horizon)) → (encodedQuote d.low d.high d.shutoff (x.post v0 v1 v2))))))) ∧
    (∀ v0 : p.Curve, (∀ v1 : p.Omega, (∀ v2 : p.Curve, (∀ v3 : p.Omega, (∀ v4 : ℝ, ((((0 ≤ v4) ∧ (v4 ≤ d.horizon)) ∧ (∀ v5 : ℝ, (((0 ≤ v5) ∧ (v5 < v4)) → ((d.poisson v1 (d.integral v5 (fun v6 : ℝ => (if ((x.post v0 v1 v6) = 0) then 0 else (d.demand v0 (x.post v0 v1 v6)))))) = (d.poisson v3 (d.integral v5 (fun v6 : ℝ => (if ((x.post v2 v3 v6) = 0) then 0 else (d.demand v2 (x.post v2 v3 v6)))))))))) → ((x.post v0 v1 v4) = (x.post v2 v3 v4)))))))) ∧
    (∀ v0 : p.Curve, (d.almostSure (fun v1 : p.Omega => ((d.poisson v1 (d.integral d.horizon (fun v2 : ℝ => (if ((x.post v0 v1 v2) = 0) then 0 else (d.demand v0 (x.post v0 v1 v2)))))) ≤ d.inventory))))
  observe := fun _ x => x
  value := fun d x =>
    (sSup (Set.range (fun v0 : p.Curve => (1 - ((d.expect (fun v1 : p.Omega => (d.stieltjes d.horizon (x.post v0 v1) (fun v2 : ℝ => (d.poisson v1 (d.integral v2 (fun v3 : ℝ => (if ((x.post v0 v1 v3) = 0) then 0 else (d.demand v0 (x.post v0 v1 v3)))))))))) / (d.benchmark v0))))))
  sense := .min

def revenue {p : Parameter} (d : Input p) (x : Plan p) (c : p.Curve) :=
  d.expect (fun ω => d.stieltjes d.horizon (x.post c ω) (fun t =>
    d.poisson ω (d.integral t (fun u => if x.post c ω u = 0 then 0 else d.demand c (x.post c ω u)))))
def upper {p : Parameter} (d : Input p) (x : Plan p) (ρ : ℝ) :=
  ∀ c : p.Curve, 1 - revenue d x c / d.benchmark c ≤ ρ
-- No clipping: the reference epigraph keeps all upper bounds. The submitted
-- bounds [0,1] are checked on the other side, not imposed here.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p × ℝ
  accepts := (directModel p).accepts
  feasible := fun d z => (directModel p).feasible d z.1 ∧ upper d z.1 z.2
  observe := fun _ z => z.1
  value := fun _ z => z.2
  sense := .min
end
end WholeReference
