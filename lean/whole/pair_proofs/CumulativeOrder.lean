import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Stieltjes
/- Placeholder regularity predicates are admitted by the raw wrapper.
Here it rejects an ordinary initial order just because it is nonzero.
This is a structural test only and is not a valid business instance. -/
namespace CumulativeAbstract
open WholeReference
noncomputable section
set_option autoImplicit false
abbrev p : Parameter := ⟨Unit⟩

def data : Input p where
  lead := 1
  gamma := 1
  unitUp := 0
  unitDown := 0
  drift := 0
  variance := 0
  holding := fun _ => 0
  init := fun _ => 0
  brown := fun _ _ => 0
  cadlagNonnegativeTime := fun g => g 0 = 0
  convex := fun _ => True
  piecewiseSmooth := fun _ => True
  boundedSlope := fun _ => True
  brownianLaw := fun m v _ => m = 0 ∧ v = 0
  measurableAt := fun _ _ => True
  halfLineIntegral := fun _ => 0
  stieltjes := fun g y => g 0*y 0
  expectation := fun f => f ()
  finiteIncrementMean := fun _ _ _ => True

def order : Plan p := ⟨fun _ t => if 0 ≤ t then 1 else 0,fun _ _ => 0⟩

theorem admitted : (model p).accepts data := by
  norm_num [model,data]

theorem valid : (model p).feasible data order := by
  refine ⟨fun _ _ => ⟨trivial,trivial⟩,?_,trivial⟩
  intro w t
  constructor
  · intro ht
    simp [order,not_le.mpr ht]
  · intro ht
    refine ⟨?_,le_rfl,?_⟩
    · simp [order,ht]
    · intro s hs
      simp [order,ht,ht.trans hs]

theorem separation : ¬ (∀ q, PlanGraph.Equivalent (model q) (submitted q)) := by
  intro h
  obtain ⟨x,hx,e,_⟩ := ((h p).2 data admitted order ((model p).value data order)).mp
    ⟨order,valid,rfl,rfl⟩
  change x = order at e
  subst x
  have bad := (hx.2.1 ()).1
  norm_num [data,order] at bad

end
end CumulativeAbstract
#print axioms CumulativeAbstract.admitted
#print axioms CumulativeAbstract.valid
#print axioms CumulativeAbstract.separation



namespace Cumulative531
open WholeReference
noncomputable section
set_option autoImplicit false
variable {p : Parameter} (d : Input p)

def regular (x : Plan p) := ∀ w : p.World,
  d.cadlagNonnegativeTime (x.up w) ∧ d.cadlagNonnegativeTime (x.down w)

theorem rows (x : Plan p) :
    (submitted p).feasible d x ↔ (model p).feasible d x ∧ regular d x := by
  change (submitted p).feasible d x ↔ _
  simp only [submitted,model,regular,zero_sub,neg_mul]
  constructor
  · rintro ⟨a,c,m,f⟩
    exact ⟨⟨a,m,f⟩,c⟩
  · rintro ⟨⟨a,m,f⟩,c⟩
    exact ⟨a,c,m,f⟩

theorem value (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  simp only [submitted,model,zero_sub,neg_mul]

theorem repaired (y : Plan p) (v : ℝ) :
    PlanGraph.Reachable (submitted p) d y v ↔
    PlanGraph.Reachable (model p) d y v ∧ regular d y := by
  constructor
  · rintro ⟨x,hx,h,hv⟩
    change x = y at h
    subst y
    obtain ⟨h1,h2⟩ := (rows d x).mp hx
    exact ⟨⟨x,h1,rfl,(value d x).symm.trans hv⟩,h2⟩
  · rintro ⟨⟨x,hx,h,hv⟩,hc⟩
    change x = y at h
    subst y
    exact ⟨x,(rows d x).mpr ⟨hx,hc⟩,rfl,(value d x).trans hv⟩

end
end Cumulative531
#print axioms Cumulative531.rows
#print axioms Cumulative531.value
#print axioms Cumulative531.repaired
namespace Cumulative531
open WholeReference MeasureTheory Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {p : Parameter}

def cadlag (g : ℝ → ℝ) :=
  (∀ t, 0 ≤ t → ContinuousWithinAt g (Set.Ici t) t) ∧
  (∀ t, 0 < t → ∃ a, Tendsto g (𝓝[<] t) (𝓝 a))

-- The cumulative amount up to and including t is a Stieltjes function.
-- Extend it by zero before time zero. A jump at zero is permitted.
def cumulative (g : ℝ → ℝ) := ∃ F : StieltjesFunction, ∀ t, g t = F t

theorem cadlagCumulative (g : ℝ → ℝ) (hg : cumulative g) : cadlag g := by
  obtain ⟨F,hF⟩ := hg
  have eq : g = ⇑F := funext hF
  subst g
  exact ⟨fun t _ => F.right_continuous t, fun t _ => ⟨_, F.mono.tendsto_leftLim t⟩⟩

def incrementLaw (d : Input p) :=
  (∀ g, cadlag g → d.cadlagNonnegativeTime g) ∧
  (∀ g u v, d.finiteIncrementMean g u v →
    ∀ w, cumulative (u w) ∧ cumulative (v w))

theorem business (d : Input p) (law : incrementLaw d) (y : Plan p) (v : ℝ) :
    PlanGraph.Reachable (model p) d y v ↔ PlanGraph.Reachable (submitted p) d y v := by
  rw [repaired]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  obtain ⟨x,hx,e,_⟩ := h
  change x = y at e
  subst y
  intro w
  obtain ⟨u,v⟩ := law.2 _ _ _ hx.2.2 w
  exact ⟨law.1 _ (cadlagCumulative _ u), law.1 _ (cadlagCumulative _ v)⟩

def realize (d : Input p) : Input p :=
  {d with cadlagNonnegativeTime := cadlag,
          finiteIncrementMean := fun g u v =>
            d.finiteIncrementMean g u v ∧ ∀ w, cumulative (u w) ∧ cumulative (v w)}

theorem supported (d : Input p) : incrementLaw (realize d) :=
  ⟨fun _ h => h,fun _ _ _ h => h.2⟩

def interpreted (m : ModelJudge.Model (Input p) (Plan p) (Value p)) :
    ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => m.Raw (realize d)
  accepts := fun d => m.accepts (realize d)
  feasible := fun d => m.feasible (realize d)
  observe := fun d => m.observe (realize d)
  value := fun d => m.value (realize d)
  sense := m.sense

theorem equivalent (p : Parameter) :
    PlanGraph.Equivalent (interpreted (model p)) (interpreted (submitted p)) :=
  ⟨rfl,fun d _ => business (realize d) (supported d)⟩
end
end Cumulative531
#print axioms Cumulative531.cadlagCumulative
#print axioms Cumulative531.business
#print axioms Cumulative531.supported
#print axioms Cumulative531.equivalent

/- An increment measure can include an atom at zero. No assumption of
continuity, right-continuity, or a left limit is made for the path. -/
namespace PaidAmounts
open WholeReference Cumulative531 MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
variable {p : Parameter}

def fromOrders (x : ℝ → ℝ) := ∃ μ : Measure ℝ, ∀ t : ℝ,
    μ (Iic t) ≠ ∞ ∧ x t = (μ (Iic t)).toReal

theorem continuityOfCounts {x : ℝ → ℝ} (h : fromOrders x) : cadlag x := by
  obtain ⟨μ,m⟩ := h
  have eq : x = fun s => (μ (Iic s)).toReal := funext fun s => (m s).2
  have monotone : Monotone x := by
    intro a b hab
    rw [(m a).2,(m b).2]
    exact ENNReal.toReal_mono (m b).1 (measure_mono (Iic_subset_Iic.mpr hab))
  refine ⟨?_,fun t _ => ⟨_,monotone.tendsto_leftLim t⟩⟩
  intro t _
  have inter : (⋂ r > t, Iic r) = Iic t := by
    ext s
    simp only [mem_iInter,mem_Iic]
    constructor
    · intro hall
      by_contra! ht
      obtain ⟨r,hr,hs⟩ := exists_between ht
      exact (not_le.mpr hs) (hall r hr)
    · exact fun hst r hr => hst.trans hr.le
  have fc := tendsto_measure_biInter_gt (μ:=μ) (s:=Iic) (a:=t)
     (fun _ _ => measurableSet_Iic) (fun _ _ _ h => Iic_subset_Iic.mpr h)
     ⟨t+1,lt_add_one _,(m _).1⟩
  rw [inter] at fc
  rw [eq]
  apply continuousWithinAt_Ioi_iff_Ici.mp
  exact (ENNReal.continuousAt_toReal (m t).1).tendsto.comp fc

/-- The only operator data used are the meaning of the path predicate
and the existence of the order measures underlying expected increments. -/
theorem allOrders (d : Input p)
    (right : ∀ x, cadlag x → d.cadlagNonnegativeTime x)
    (increments : ∀ x : Plan p, (model p).feasible d x →
      ∀ w, fromOrders (x.up w) ∧ fromOrders (x.down w)) (y : Plan p) (cost : ℝ) :
    PlanGraph.Reachable (model p) d y cost ↔
    PlanGraph.Reachable (submitted p) d y cost := by
  rw [repaired]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  obtain ⟨x,hx,e,_⟩ := h
  change x = y at e
  subst y
  intro w
  obtain ⟨a,b⟩ := increments x hx w
  exact ⟨right _ (continuityOfCounts a),right _ (continuityOfCounts b)⟩
end
end PaidAmounts
#print axioms PaidAmounts.continuityOfCounts
#print axioms PaidAmounts.allOrders
