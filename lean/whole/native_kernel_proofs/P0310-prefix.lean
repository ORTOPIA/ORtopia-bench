theorem groupIf {p : Parameter} (d : Input p) (i : Fin p.regions) (g : Fin p.groups) (a b : ℝ) :
    @ite ℝ (d.regionGroup i = g) (Classical.propDecidable _) a b =
      (if d.regionGroup i=g then a else b) := by by_cases h : d.regionGroup i=g <;> simp [h]

def groupDemand {p : Parameter} (d : Input p) (g : Fin p.groups) : ℝ :=
  ∑ i, if d.regionGroup i = g then ∑ l, d.demand i l else 0

theorem partitionSum {p : Parameter} (d : Input p) (f : Fin p.regions → ℝ) :
    (∑ g, ∑ i, if d.regionGroup i=g then f i else 0) = ∑ i, f i := by
  rw [Finset.sum_comm]; simp

theorem orderThree {a b c : Nat} (f : Fin a → Fin b → Fin c → ℝ) :
    (∑ k, ∑ m, ∑ i, f i m k) = ∑ i, ∑ m, ∑ k, f i m k := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin c))) (t := (Finset.univ : Finset (Fin a)))]
  rw [Finset.sum_comm]

theorem weightedThree {p : Parameter} (d : Input p) (g : Fin p.groups)
    (f : Fin p.regions → Fin p.centers → Fin p.kinds → ℝ) :
    (∑ l, ∑ m, ∑ i, if d.regionGroup i=g then f i m l else 0) =
     ∑ i, if d.regionGroup i=g then ∑ m, ∑ l, f i m l else 0 := by
  rw [orderThree]; apply Finset.sum_congr rfl; intro i _
  by_cases hi : d.regionGroup i=g <;> simp [hi]

theorem zeroShip {p : Parameter} (d : Input p) (x : Plan p)
    (legalData : legal d) (hf : feasible d x) (g : Fin p.groups) (hg : groupDemand d g = 0)
    (i : Fin p.regions) (hi : d.regionGroup i=g) (m : Fin p.centers) (l : Fin p.kinds) : x m i l = 0 := by
  have dn := legalData.1
  have region : (∑ j, d.demand i j) ≤ groupDemand d g := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun k => if d.regionGroup k=g then ∑ j, d.demand k j else 0)
      (fun k _ => by by_cases h : d.regionGroup k = g <;> simp [h, Finset.sum_nonneg (fun j _ => dn k j)]) (Finset.mem_univ i)
    simpa [groupDemand,hi] using h
  have one := Finset.single_le_sum (s := Finset.univ) (f := d.demand i) (fun j _ => dn i j) (Finset.mem_univ l)
  have xx := Finset.single_le_sum (s := Finset.univ) (f := fun k => x k i l) (fun k _ => hf.1 k i l) (Finset.mem_univ m)
  exact le_antisymm (hg ▸ le_trans xx (le_trans (hf.2.1 i l) (le_trans one region))) (hf.1 m i l)
