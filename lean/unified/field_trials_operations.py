"""Construct explicit typed input witnesses for operational models."""

from . import templates


def custom(pid):
    return WITNESSES.get(pid)


def prelude(pid):
    """Reuse only the typed data and its admission proof from pinned sources.

    Stop before any submitted model, payoff comparison or archived verdict.
    The enclosing namespace supplies the current gold and the trial type.
    """
    if pid == "P0468":
        text = templates.source(
            "5927e66c42feb9a47bcd31a8998b22a570f3408fd7906f5e783c2c9678e1f860"
        ).decode()
        return (
            "section\n"
            + text[text.index("open LearningQueues") : text.index("end TwoQueues")]
            + "end TwoQueues\nend\n"
        )
    if pid == "P0467":
        text = templates.source(
            "e45ae657422afa8b3603be853372c31c2e23886e1f6871682f69863d98ab0c6c"
        ).decode()
        return (
            "section\nopen BrownianQueue MeasureTheory ProbabilityTheory Set Filter\nopen scoped NNReal ENNReal Topology BigOperators\nnamespace ZeroQueue\n"
            + text[text.index("abbrev q :") : text.index("def control (s :")]
            + "end ZeroQueue\nend\n"
        )
    return ""


WITNESSES = {
    "P0460": (
        "⟨1, 0, 1, 1⟩",
        "⟨fun _ => 0, fun _ _ _ _ => 0, 0, fun _ _ _ => 0, fun _ _ => 0, fun i j => (i,j), fun _ => {fun _ _ _ _ => 0}, fun _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ => 1, fun _ _ => 0, fun _ _ _ => 0, 1, 1, 2, 0, (1/2)⟩",
        """
have eq : ∀ i j : PhysicalFreight.I m, i=j := fun _ _ => Subsingleton.elim _ _
have init : ∀ s, PhysicalFreight.initial a s := fun _ => ⟨rfl,0,rfl⟩
have zero : ∀ s b i j l, PhysicalFreight.carry a s b i j l=0 := by
  intro s b i j l
  rw [PhysicalFreight.carry, if_pos (Or.inl (eq i j))]
refine ⟨by norm_num [a],by norm_num [a],⟨?_,?_⟩,?_,?_,fun _ _ => rfl,?_,fun _ _ _ => rfl⟩
· exact fun t i j => ⟨by simpa [a,PhysicalFreight.paths] using eq i j, fun _ _ => Nat.zero_le _⟩
· intro i j
  refine ⟨⟨[],by simp [PhysicalFreight.flatPath,a,eq i j]⟩,?_⟩
  intro zs c h
  cases zs with
  | nil => simp [PhysicalFreight.flatPath] at h; exact le_of_eq h.2.symm
  | cons z zs => simp [PhysicalFreight.flatPath,a] at h
· refine ⟨init _,fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,rfl,rfl⟩,?_,fun s => ⟨s,init s,Relation.ReflTransGen.refl⟩⟩
  intro s b _
  refine ⟨fun o => ⟨0,rfl,?_⟩,?_⟩
  · intro i j l; rw [zero]; rfl
  · intro i j l h; rw [zero] at h; exact (lt_irrefl _ h).elim
· intro t; norm_num [a,m,PhysicalFreight.O,Fin.sum_univ_one]
· intro t o i j l h; exact (lt_irrefl _ h).elim
""",
    ),
    "P0462": (
        "2",
        "⟨fun i j => if i = j then 0 else 1, (3/2), (1/2), fun n => if n=0 then 1 else 0, 1⟩",
        """
have bound : ∀ n : Nat, (∑ k : Fin n, (if k.val=0 then (1:ℝ) else 0)) ≤ 1 := by
  intro n
  cases n with
  | zero => simp
  | succ n => rw [Fin.sum_univ_succ]; norm_num [Fin.val_succ]
have cap : AllocationVariants.series (fun k => if k=0 then 1 else 0) = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨1,?_⟩,?_⟩
  · norm_num [Fin.sum_univ_one]
  · rintro _ ⟨n,rfl⟩
    exact bound n
have h : (fun k : Nat => (if k=0 then (1:ℝ) else 0)*((k+1:Nat):ℝ)) = (fun k => if k=0 then 1 else 0) := by
  funext k
  by_cases h : k=0 <;> simp [h]
refine ⟨by decide,by norm_num [a],by norm_num [a],by norm_num [a],?_,bound,cap,?_,?_⟩
· intro k
  simp only [a]
  split <;> norm_num
· intro n
  have hh := bound n
  convert hh using 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrFun h k.val
· exact (congrArg AllocationVariants.series h).trans cap
""",
    ),
    "P0467": (
        "ZeroQueue.q",
        "ZeroQueue.d",
        """
exact ZeroQueue.ok
""",
    ),
    "P0468": (
        "TwoQueues.q",
        "TwoQueues.d",
        """
exact TwoQueues.validInput
""",
    ),
    "P0483": (
        "⟨1, 2, 1⟩",
        "⟨fun _ => ⟨0,∅,[]⟩, fun _ => 1, fun _ => 2, fun _ => 0, 1, 1, ⟨0,0,1⟩, fun _ => ⟨1,0,2⟩, fun _ => 1⟩",
        """
have fit : ∀ (r : Finset (WholeReference.Person m)) (l : List (WholeReference.Stop m)), WholeReference.fits 2 r l := by
  intro r l
  induction l generalizing r with
  | nil => exact Finset.card_le_univ _
  | cons s l ih => exact ⟨Finset.card_le_univ _,ih _⟩
refine ⟨by decide,by norm_num [a,m,WholeReference.Branch,Fin.sum_univ_one],by norm_num [a],?_,?_,?_,?_,?_⟩
· intro v
  exact ⟨by norm_num [a], rfl, fit _ _⟩
· simp [a]
· simp [WholeReference.fresh,a]
· intro h
  exact ⟨by simp [WholeReference.fresh,a],by change (1:Fin 2)≠0; decide⟩
· exact fun _ _ => ⟨fun _ => fit _ _,fun _ _ _ _ => fit _ _⟩
""",
    ),
}
