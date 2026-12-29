import Submission
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
/-- Unedited first conjunct of compiled 'feasible' (P_info). -/
def necessaryInfo (p : GParam) (d : GInput p) (x : GPlan p) : Prop :=
  (∀ v842 : (ℝ), ((((0) ≤ v842) ∧ (v842 ≤ (WholeReference.Input.horizon d))) → (∀ v853 : (((WholeReference.Parameter.Curve p) → ((WholeReference.Parameter.Omega p) → (Prop))) → (Prop)), (((v853 (fun v867 : (WholeReference.Parameter.Curve p) => (fun v870 : (WholeReference.Parameter.Omega p) => (True)))) ∧ (∀ v874 : ((WholeReference.Parameter.Curve p) → ((WholeReference.Parameter.Omega p) → (Prop))), ((v853 v874) → (v853 (fun v888 : (WholeReference.Parameter.Curve p) => (fun v891 : (WholeReference.Parameter.Omega p) => (¬ (v874 v888 v891))))))) ∧ (∀ v899 : ((Nat) → ((WholeReference.Parameter.Curve p) → ((WholeReference.Parameter.Omega p) → (Prop)))), ((∀ v910 : (Nat), (v853 (v899 v910))) → (v853 (fun v919 : (WholeReference.Parameter.Curve p) => (fun v922 : (WholeReference.Parameter.Omega p) => (∃ v925 : (Nat), (v899 v925 v919 v922))))))) ∧ (∀ v932 : (ℝ), ((((0) ≤ v932) ∧ (v932 < v842)) → (∀ v942 : (ℝ), ((v853 (fun v947 : (WholeReference.Parameter.Curve p) => (fun v950 : (WholeReference.Parameter.Omega p) => ((((WholeReference.Plan.post x) v947 v950) v932) ≤ v942)))) ∧ (v853 (fun v964 : (WholeReference.Parameter.Curve p) => (fun v967 : (WholeReference.Parameter.Omega p) => (((WholeReference.Input.poisson d) v967 ((WholeReference.Input.integral d) v932 (fun v979 : (ℝ) => (if ((((WholeReference.Plan.post x) v964 v967) v979) = (0)) then (0) else ((WholeReference.Input.demand d) v964 (((WholeReference.Plan.post x) v964 v967) v979)))))) ≤ v942))))))))) → (∀ v1004 : (ℝ), (v853 (fun v1008 : (WholeReference.Parameter.Curve p) => (fun v1011 : (WholeReference.Parameter.Omega p) => ((((WholeReference.Plan.post x) v1008 v1011) v842) ≤ v1004)))))))))
theorem actualNecessity {p : GParam} {d : GInput p} {x : GPlan p}
    (h : (submitted p).feasible d x) : necessaryInfo p d x := h.1
#print axioms actualNecessity
end
