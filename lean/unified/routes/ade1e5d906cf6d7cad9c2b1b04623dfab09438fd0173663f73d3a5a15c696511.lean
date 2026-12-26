import Proof
-- status: values
-- scope: 全输入、每个规划量的目标值集一致。零质量事件在并列时选拒绝，避免透支。未宣称所有离轨策略或辅助输出逐项相同。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Probe Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam}
def fallback : Choices p := ⟨fun _ => .reject,fun _ _ => false⟩
lemma safeMoney {d : Input p} {t h b : ℕ} {y : Volumes p} {u : Choices p} {z : Step p}
    (hy : solved d t h b y) (hu : u = complete y fallback) :
    (yes u z → 0 < h) ∧ (u.first z.1 = .probe → 0 < b) := by
  have hi := hy.1.1 z.1
  have hn (j : Public p) : 0 ≤ ∑ k, y.hire j k :=
    Finset.sum_nonneg fun k _ => ((hy.1.1 j).2.2.2.2 k).1
  have mh : y.direct z.1+(∑ k, y.hire z.1 k) ≤ (h:ℝ) :=
    (Finset.single_le_sum (f:=fun j => y.direct j+∑ k,y.hire j k)
      (fun j _ => add_nonneg (hy.1.1 j).1 (hn j)) (Finset.mem_univ z.1)).trans hy.1.2.1
  have mb : y.probe z.1 ≤ (b:ℝ) :=
    (Finset.single_le_sum (f:=y.probe) (fun j _ => (hy.1.1 j).2.1)
      (Finset.mem_univ z.1)).trans hy.1.2.2
  have pos (e : u.first z.1 ≠ .reject) : 0 < Probe.rank y z.1 (u.first z.1) := by
    by_contra! bad
    have a := (completes y fallback z).1
    rw [← hu] at a
    have win : wins y z.1 .reject := fun v => (a v).trans (bad.trans hi.2.2.1)
    exact e (hu ▸ show (complete y fallback).first z.1 = .reject from if_pos win)
  constructor
  · intro hv
    apply (Nat.cast_pos (α:=ℝ)).mp
    apply lt_of_lt_of_le _ mh
    rcases hv with ha|⟨ha,hp⟩
    · have t := pos (by simp [ha])
      rw [ha] at t
      exact add_pos_of_pos_of_nonneg t (hn z.1)
    · have hh : 0 < y.hire z.1 z.2 := by
        by_contra! bad
        have a : hires y z false := bad.trans (hi.2.2.2.2 z.2).2.1
        rw [hu] at hp
        have ab : (complete y fallback).second z.1 z.2 = false := if_pos a
        simp [ab] at hp
      exact add_pos_of_nonneg_of_pos hi.1 (lt_of_lt_of_le hh (Finset.single_le_sum
        (f:=y.hire z.1) (fun k _ => (hi.2.2.2.2 k).1) (Finset.mem_univ _)))
  · intro ha
    have t := pos (by simp [ha])
    rw [ha] at t
    exact Nat.cast_pos.mp (lt_of_lt_of_le t mb)
lemma safeAccounts {d : Input p} {x : Decision p} (hf : full d x) (l : List (Step p))
    (safe : ∀ t h b, x.policy t h b = complete (x.solution t h b) fallback) (ht : l.length ≤ d.realized.length) (H B : ℕ)
    (hh : H ≤ d.resource) (hb : B ≤ d.probes) :
    ∃ h b, h l.length = H ∧ b l.length = B ∧ track d x.policy x.solution l h b := by
  induction l generalizing H B with
  | nil => exact ⟨fun _ => H,fun _ => B,rfl,rfl,fun i => Fin.elim0 i⟩
  | cons a l ih =>
    let n := l.length+1
    obtain ⟨hy,hc⟩ := hf n H B (Nat.succ_pos _) ht hh hb
    have hm := safeMoney (u:=x.policy n H B) (z:=a) hy (safe n H B)
    let h' := if yes (x.policy n H B) a then H-1 else H
    let b' := if (x.policy n H B).first a.1=.probe then B-1 else B
    have h0 : (h':ℝ) + (if yes (x.policy n H B) a then 1 else 0) = H := by
      by_cases e : yes (x.policy n H B) a
      · rw [if_pos e,show h'=H-1 from if_pos e,Nat.cast_sub (hm.1 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show h'=H from if_neg e,add_zero]
    have b0 : (b':ℝ) + (if (x.policy n H B).first a.1=.probe then 1 else 0) = B := by
      by_cases e : (x.policy n H B).first a.1=.probe
      · rw [if_pos e,show b'=B-1 from if_pos e,Nat.cast_sub (hm.2 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show b'=B from if_neg e,add_zero]
    obtain ⟨h,b,h1,b1,tr⟩ := ih
      (by simp at ht; omega) h' b' (by dsimp only [h'];split <;> omega) (by dsimp only [b'];split <;> omega)
    let hh' := setTop h n H
    let bb' := setTop b n B
    have hu : hh' n=H := if_pos rfl
    have bu : bb' n=B := if_pos rfl
    refine ⟨hh',bb',hu,bu,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change solved d n (hh' n) (bb' n) (x.solution n (hh' n) (bb' n)) ∧
        localRule (x.solution n (hh' n) (bb' n)) (x.policy n (hh' n) (bb' n)) a ∧
        budget hh' bb' n (x.policy n (hh' n) (bb' n)) a
      have hu' : hh' (n-1)=h' := (keep h H (show l.length ≤ l.length from le_rfl)).trans h1
      have bu' : bb' (n-1)=b' := (keep b B (show l.length ≤ l.length from le_rfl)).trans b1
      rw [budget,hu,bu,hu',bu']
      exact ⟨hy,hc a,h0,b0⟩
    | succ i =>
      dsimp only
      rw [tail_time]
      exact appendTrack tr H B i

theorem R14 : ∀ p : GParam, (model p).sense = (submitted p).sense ∧
    ∀ d : Input p,(model p).accepts d → ∀ (m : Volumes p) (v : ℝ),
    (∃ x : Decision p, (model p).feasible d x ∧ x.volume=m ∧ (model p).value d x=v) ↔
    ∃ a : Data p,(submitted p).feasible d a ∧ a.1.volume=m ∧ (submitted p).value d a=v := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd m v
  constructor
  · intro h
    obtain ⟨hl,hv⟩ := (Probe.planning hd m v).mp h
    let base : Plan p := ⟨⟨m,fun _ _ _ => fallback⟩,none,0,conditional d⟩
    let init : Allocation p := fun _ _ _ => m
    let x := extend hd base init
    have hf : full d x := fullExtension hd _ _
    obtain ⟨h,b,hh,hb,tr⟩ := safeAccounts hf d.realized (fun _ _ _ => rfl) le_rfl d.resource d.probes le_rfl le_rfl
    have ag : agreement x.policy x.policy h b d.realized := fun _ => ⟨rfl,fun _ => rfl⟩
    have he := rollout tr ag
    rw [hh,hb] at he
    have o := oracleRec hd d.realized
    refine ⟨((gold p).observe d x,x.solution,h,b,oracle d d.realized),(verbatim _ _).mpr ?_,rfl,hv⟩
    exact ⟨hl,⟨hh,hb⟩,fun i => (tr i).1,fun i => (tr i).2.1.1,fun i => (tr i).2.1.2,
      fun i => (tr i).2.2,he,o.1,fun i H B => ⟨o.2 i H B,(oracleValue hd _ _ o _ _).symm⟩⟩
  · rintro ⟨⟨x,y,h,b,z⟩,hx,rfl,rfl⟩
    obtain ⟨u,hu,h1,h2,_⟩ := toGold hd x y h b z hx
    exact ⟨u,hu,h1,h2⟩
end
#print axioms R14
#check R14

