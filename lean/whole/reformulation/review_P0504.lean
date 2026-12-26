open scoped BigOperators
namespace Queue
variable {p : GParam}
structure HalfLine (d : GInput p) : Prop where
  eq : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g
theorem price (d : GInput p) (h : HalfLine d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,submitted,WholeReference.model]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun c => d.holding i * c)
  apply congrArg d.expect
  funext w
  apply h.eq
  intro t ht
  simp only [if_pos ht,neg_mul,pow_two,mul_div_assoc]

def empty (d : GInput p) (x : GPlan p) (w : p.Omega) (r : Fin p.nResource) (t : ℝ) : Prop :=
  (∑ i, if d.needs r i then
     ((↑(d.initial i w + d.arrivals i w t - d.completions i w (x.service i w t))) : ℝ)
     else 0) = 0

def rightStep (a : ℝ → Prop) :=
  ∀ t, 0 ≤ t → ∃ u : ℝ, t < u ∧ ∀ v, t ≤ v → v < u → (a v ↔ a t)

structure Laws (d : GInput p) extends HalfLine d : Prop where
  steps : ∀ x : GPlan p, ∀ w,
    (∀ i, d.continuousPath (x.service i w) ∧ ∀ s t, 0 ≤ s → s ≤ t → x.service i w s ≤ x.service i w t) →
    ∀ r, rightStep (empty d x w r)
  primitive : ∀ (a : ℝ → Prop) (f : ℝ → ℝ), rightStep a →
    (∀ t, 0 ≤ t → f t = d.integral (fun s => if 0 ≤ s ∧ s ≤ t ∧ a s then 1 else 0)) →
    ∀ t, 0 ≤ t → (d.increasesAt f t ↔ a t)

theorem forward (d : GInput p) (h : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) : (gold p).feasible d x := by
  obtain ⟨m,a,b,c,_,idle⟩ := hx
  refine ⟨m,?_,?_,?_,?_⟩
  · intro w i
    exact ⟨(a i w).1,(a i w).2.1,fun s t u =>
      ((a i w).2.2 t (u.1.trans u.2)).2.2 s u⟩
  · intro w r
    exact ⟨(b r w).1,(b r w).2.1,fun s t u => (((b r w).2.2 t (u.1.trans u.2)).2 s u).1⟩
  · intro w t ht i
    have k := (c i w).2 t ht
    exact ⟨sub_nonneg.mpr k.2.1,k.2.2⟩
  · intro w t ht r heavy
    have reg := h.steps x w (fun i => ⟨(a i w).2.1,fun s t hs st =>
      ((a i w).2.2 t (hs.trans st)).2.2 s ⟨hs,st⟩⟩) r
    have grow := h.primitive (empty d x w r)
      (fun u => u - ∑ i, if d.needs r i then x.service i w u else 0)
      reg (idle r w heavy) t ht
    rw [grow]
    unfold empty
    have ce : ∀ z : Fin p.nJob → ℤ,
        (∑ i, if d.needs r i then (z i : ℝ) else 0) = 0 ↔
        (∑ i, if d.needs r i then z i else 0) = 0 := by
      intro z
      have eq : ∀ i, (if d.needs r i then (z i : ℝ) else 0) =
          (↑(if d.needs r i then z i else 0) : ℝ) := by
        intro i; split <;> simp
      simp only [eq,← Int.cast_sum,Int.cast_eq_zero]
    exact ce (fun i => d.initial i w + d.arrivals i w t -
       d.completions i w (x.service i w t))
end Queue

/-- One-way soundness. The reverse direction also needs the FIFO
no-service-before-arrival restriction, absent from the public equations. -/
theorem effective (p : GParam) (d : GInput p) (h : Queue.Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d x ∧ (gold p).value d x = (submitted p).value d x :=
  ⟨Queue.forward d h x hx,Queue.price d h.toHalfLine x⟩
end
#print axioms effective
