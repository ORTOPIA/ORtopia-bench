import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0539 · 采用有限时域无折扣团队总奖励。共享公共编号和本地合法动作、观测集，Hist 是有限本地观测串，按接收符号追加，策略在不可达历史上也取合法动作。联合观测编号与全部合法组合一一对应。依历史选择动作，对后继状态和联合观测依次求和。
structure Parameter where
  nAgent : Nat
  nState : Nat
  nAction : Nat
  nSignal : Nat
  nJoint : Nat
  Hist : Type

structure Input (p : Parameter) where
  initial : (Fin p.nState)
  horizon : Nat
  emptyHist : p.Hist
  appendSignal : (p.Hist → ((Fin p.nSignal) → p.Hist))
  allowed : ((Fin p.nAgent) → ((Fin p.nAction) → Prop))
  signalOf : ((Fin p.nAgent) → ((Fin p.nSignal) → Prop))
  component : ((Fin p.nJoint) → ((Fin p.nAgent) → (Fin p.nSignal)))
  transition : ((Fin p.nState) → (((Fin p.nAgent) → (Fin p.nAction)) → ((Fin p.nState) → ℝ)))
  reward : ((Fin p.nState) → (((Fin p.nAgent) → (Fin p.nAction)) → ((Fin p.nState) → ℝ)))
  observation : ((Fin p.nState) → (((Fin p.nAgent) → (Fin p.nAction)) → ((Fin p.nState) → ((Fin p.nJoint) → ℝ))))

structure Plan (p : Parameter) where
  localRule : ((Fin p.nAgent) → (p.Hist → (Fin p.nAction)))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nAgent ≥ 2) ∧ (0 < d.horizon) ∧ (d.horizon < p.nState)) ∧
    (∀ v0 : p.Hist, (∀ v1 : (Fin p.nSignal), ((d.appendSignal v0 v1) ≠ d.emptyHist))) ∧
    (∀ v0 : p.Hist, (∀ v1 : p.Hist, (∀ v2 : (Fin p.nSignal), (∀ v3 : (Fin p.nSignal), (((d.appendSignal v0 v2) = (d.appendSignal v1 v3)) → ((v0 = v1) ∧ (v2 = v3))))))) ∧
    (∀ v0 : (p.Hist → Prop), (((v0 d.emptyHist) ∧ (∀ v1 : p.Hist, (∀ v2 : (Fin p.nSignal), ((v0 v1) → (v0 (d.appendSignal v1 v2)))))) → (∀ v1 : p.Hist, (v0 v1)))) ∧
    (∀ v0 : (Fin p.nJoint), (∀ v1 : (Fin p.nAgent), (d.signalOf v1 (d.component v0 v1)))) ∧
    (∀ v0 : (Fin p.nJoint), (∀ v1 : (Fin p.nJoint), (((d.component v0) = (d.component v1)) → (v0 = v1)))) ∧
    (∀ v0 : ((Fin p.nAgent) → (Fin p.nSignal)), ((∀ v1 : (Fin p.nAgent), (d.signalOf v1 (v0 v1))) → (∃ v1 : (Fin p.nJoint), ((d.component v1) = v0)))) ∧
    (∀ v0 : (Fin p.nState), (∀ v1 : ((Fin p.nAgent) → (Fin p.nAction)), ((∀ v2 : (Fin p.nAgent), (d.allowed v2 (v1 v2))) → (((∑ v2 : (Fin p.nState), (d.transition v0 v1 v2)) = 1) ∧ (∀ v2 : (Fin p.nState), (((0 ≤ (d.transition v0 v1 v2)) ∧ ((d.transition v0 v1 v2) ≤ 1) ∧ (∃ v3 : Int, (∃ v4 : Nat, ((v4 > 0) ∧ (((↑(v3) : ℝ) / (↑(v4) : ℝ)) = (d.transition v0 v1 v2)))))) ∧ (∃ v3 : Int, (∃ v4 : Nat, ((v4 > 0) ∧ (((↑(v3) : ℝ) / (↑(v4) : ℝ)) = (d.reward v0 v1 v2))))) ∧ ((∑ v3 : (Fin p.nJoint), (d.observation v0 v1 v2 v3)) = 1) ∧ (∀ v3 : (Fin p.nJoint), ((0 ≤ (d.observation v0 v1 v2 v3)) ∧ ((d.observation v0 v1 v2 v3) ≤ 1) ∧ (∃ v4 : Int, (∃ v5 : Nat, ((v5 > 0) ∧ (((↑(v4) : ℝ) / (↑(v5) : ℝ)) = (d.observation v0 v1 v2 v3)))))))))))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nAgent), (∀ v1 : p.Hist, (d.allowed v0 (x.localRule v0 v1))))
  observe := fun _ x => x
  value := fun d x =>
    ((Nat.rec (motive := fun _ => ((Fin p.nState) → (((Fin p.nAgent) → p.Hist) → ℝ))) (fun _v0 : (Fin p.nState) => (fun _v1 : ((Fin p.nAgent) → p.Hist) => (0 : ℝ))) (fun _v0 : Nat => (fun v1 : ((Fin p.nState) → (((Fin p.nAgent) → p.Hist) → ℝ)) => (fun v2 : (Fin p.nState) => (fun v3 : ((Fin p.nAgent) → p.Hist) => (∑ v4 : (Fin p.nState), ((d.transition v2 (fun v5 : (Fin p.nAgent) => (x.localRule v5 (v3 v5))) v4) * ((d.reward v2 (fun v5 : (Fin p.nAgent) => (x.localRule v5 (v3 v5))) v4) + (∑ v5 : (Fin p.nJoint), ((d.observation v2 (fun v6 : (Fin p.nAgent) => (x.localRule v6 (v3 v6))) v4 v5) * (v1 v4 (fun v6 : (Fin p.nAgent) => (d.appendSignal (v3 v6) (d.component v5 v6))))))))))))) d.horizon) d.initial (fun _v0 : (Fin p.nAgent) => d.emptyHist))
  sense := .max

end
end WholeReference
