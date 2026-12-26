namespace Feeder
variable {p : GParam}
abbrev linePair (d : GInput p) (f : ℝ → ℝ → ℝ) :=
  d.integral 0 d.lengthRoad (fun u => d.integral 0 d.widthRoad (f u))
structure Laws (d : GInput p) : Prop where
  finite : ∀ f, d.continuousArea d.lengthRoad d.widthRoad f →
    d.finiteArea d.lengthRoad d.widthRoad f
  add : ∀ f g, d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad g →
    d.continuousArea d.lengthRoad d.widthRoad (fun u v => f u v + g u v)
  scale : ∀ (c : ℝ) f, d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad (fun u v => c * f u v)
  sum : ∀ f g, d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad g →
    d.areaIntegral d.lengthRoad d.widthRoad (fun u v => f u v + g u v) =
      linePair d f + linePair d g
  hom : ∀ (c : ℝ) f, d.continuousArea d.lengthRoad d.widthRoad f →
    d.areaIntegral d.lengthRoad d.widthRoad (fun u v => c * f u v) =
      c * d.areaIntegral d.lengthRoad d.widthRoad f

theorem half (a b c e : ℝ) : a / 2 * b * c * e = a * b * c * e / 2 := by ring
theorem ride (a b s u v f g q z : ℝ) :
    a * s * u * f * q + b * s * v * g * z =
    s * (a * u * f * q + b * v * g * z) := by ring

theorem value (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  obtain ⟨f,g⟩ := ha.2.1
  have m := h.hom (d.alight + d.board) _ (h.add _ _ f g)
  rw [h.sum _ _ f g] at m
  simp only [gold,submitted,WholeReference.model,half,ride,m,linePair]
  ring

theorem feas (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  obtain ⟨f,g⟩ := ha.2.1
  have m := h.finite _ (h.scale (d.alight + d.board) _ (h.add _ _ f g))
  simp only [gold,submitted,WholeReference.model,half,ride,max_le_iff,and_assoc]
  constructor
  · rintro ⟨s,u,v,b,pos,cap,head,stop,loss,_,walk,wp,wd,cruise,tail,load,mile,hours⟩
    refine ⟨?_,fun i hi => (pos i hi).2.2.2,s,u,v,b,cap,head,
      walk,wp,wd,cruise,tail,load,stop,mile,hours,loss⟩
    intro i hi
    exact ⟨(pos i hi).1,(pos i hi).2.1,(pos i hi).2.2.1⟩
  · rintro ⟨pos,gap,s,u,v,b,cap,head,walk,wp,wd,cruise,tail,load,stop,mile,hours,loss⟩
    refine ⟨s,u,v,b,?_,cap,head,stop,loss,m,walk,wp,wd,cruise,tail,load,mile,hours⟩
    intro i hi
    exact ⟨(pos i hi).1,(pos i hi).2.1,(pos i hi).2.2,gap i hi⟩
end Feeder

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Feeder.Laws d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Feeder.feas d h.1 h.2 x).mp hx,rfl,(Feeder.value d h.1 h.2 x).symm⟩
  · exact fun d h x hx => ⟨x,(Feeder.feas d h.1 h.2 x).mpr hx,rfl,Feeder.value d h.1 h.2 x⟩
end
#print axioms effective
