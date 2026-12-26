import Repair
set_option autoImplicit false
noncomputable section
namespace Audit478
open EmptyRemainder RenewalMaintenance
-- For v319=v248=0 (and v706=v634=0) the term following renewed in
-- Submission.lean:13 vanishes for either mode. Compare this local term,
-- not the value of an entire multilevel feasible solution.
def i : C p := ⟨0,by decide⟩
def frozenUpdate (fast : Bool) :=
  d.renewed i + ((0:ℝ)-0) * (d.natural i + (if fast then d.extra i else 0))
def frozenCost :=
  d.slow * |frozenUpdate false - d.reference i| +
  d.fast * |frozenUpdate true - d.reference i| + d.costScale * d.renewalCost i
theorem changed : (gold p).accepts d ∧ highOK d d.initial high ∧
    frozenUpdate true = 0 ∧ RenewalMaintenance.cond d d.initial high i true 1 = 1 ∧
    frozenCost = 1 ∧ highCost d d.initial high = 3/2 := by
  refine ⟨accept,selected,?_,?_,?_,?_⟩
  all_goals norm_num [frozenUpdate,frozenCost,highCost,RenewalMaintenance.cond,
    d,high,i,p,C,Fin.sum_univ_one]
#print axioms Audit478.changed
#check Audit478.changed
end Audit478
end
