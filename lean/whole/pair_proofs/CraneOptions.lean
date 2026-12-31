import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace CraneOptions
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}



def canonical (d : Input p) (u : PortPlan p) :=
  ∀ i t q, d.allowed i q = false → u.crane i t q = false
def clean (d : Input p) (x : Plan p) : Plan p :=
  {x with port := {x.port with crane := fun i t q => d.allowed i q && x.port.crane i t q}}
theorem canon (d : Input p) (x : Plan p) : canonical d (clean d x).port :=
  fun i t q h => by simp [clean,h]
theorem undo (d : Input p) (x : Plan p) (h : canonical d x.port) : clean d x = x := by
  have z : (fun i t q => d.allowed i q && x.port.crane i t q) = x.port.crane := by
    funext i t q
    cases a : d.allowed i q
    · simp [h i t q a]
    · simp
  unfold clean; rw [z]
theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem upper (a b : Bool) : bit (a && b) ≤ bit b := by cases a <;> cases b <;> simp [bit]
theorem hours (d : Input p) (x : Plan p) (i : Ship p) (t : Hour p) :
    craneHours d (clean d x).port i t = craneHours d x.port i t := by
  unfold craneHours
  refine Finset.sum_congr rfl ?_
  intro q _
  cases h : d.allowed i q <;> simp [clean,h]
theorem cranesSame (d : Input p) (x : Plan p) (i : Ship p) (t : Hour p) :
    cranes d (clean d x).port i t = cranes d x.port i t := by
  unfold cranes
  refine Finset.sum_congr rfl ?_
  intro q _
  cases h : d.allowed i q <;> simp [clean,h]
theorem project (d : Input p) (x : Plan p) (h : feasible d x) : feasible d (clean d x) := by
  rcases h with ⟨⟨a,b,c,e,f,g,j,k⟩,r,v⟩
  refine ⟨⟨a,b,c,?_,?_,?_,?_,k⟩,r,v⟩
  · intro t q
    exact (Finset.sum_le_sum (fun i _ => upper (d.allowed i q) (x.port.crane i t q))).trans (e t q)
  · intro t; simp only [cranesSame]; exact f t
  · intro i; simp only [hours,cranesSame]; exact g i
  · intro i t; simp only [hours]; exact j i t

def one (u : PortPlan p) (i : Ship p) :=
  (∑ t, ∑ b, bit (u.marker i t b)) = 1
def location (u : PortPlan p) (i : Ship p) :=
  ∀ t b, u.marker i t b = true → u.berth i = b
theorem weight (u : PortPlan p) (i : Ship p) (s : Hour p) (c : Berth p)
    (h : one u i) (e : u.marker i s c = true) (f : Berth p → ℝ) :
    (∑ t, ∑ b, f b * bit (u.marker i t b)) = f c := by
  let g := fun x : Hour p × Berth p => bit (u.marker i x.1 x.2)
  have nn (x) (_: x ∈ Finset.univ) : 0 ≤ g x := by dsimp only [g]; unfold bit; split <;> norm_num
  have sum : ∑ x, g x = 1 := by rw [Fintype.sum_prod_type]; exact h
  have positive : g (s,c) = 1 := by simp [g,bit,e]
  have zero (x : Hour p × Berth p) (hx : x ≠ (s,c)) : g x = 0 := by
    have w : g x + g (s,c) ≤ ∑ x, g x := by
      have eq : ∑ y ∈ ({x,(s,c)}:Finset _), g y = g x + g (s,c) := by simp [hx]
      rw [←eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z hz _ => nn z hz)
    rw [positive,sum] at w
    linarith [nn x (Finset.mem_univ x)]
  suffices he : (∑ x : Hour p × Berth p, f x.2 * g x) = f c by
    rw [Fintype.sum_prod_type] at he; exact he
  rw [Finset.sum_eq_single_of_mem (s,c) (Finset.mem_univ _)]
  · simp [positive]
  · intro x _ hx; rw [zero x hx,mul_zero]
theorem weighted (u : PortPlan p) (i : Ship p) (h : one u i) (e : location u i) (f : Berth p → ℝ) :
    (∑ t, ∑ b, f b * bit (u.marker i t b)) = f (u.berth i) := by
  have a : ∃ t b, u.marker i t b = true := by
    by_contra! hf
    simp [one,bit,hf] at h
  obtain ⟨s,c,hc⟩ := a
  rw [e s c hc]
  exact weight _ _ _ _ h hc _
theorem index (u : PortPlan p) (i : Ship p) (h : one u i) :
    ((↑(u.berth i).val.succ:ℝ) = ∑ t, ∑ b, (↑b.val.succ:ℝ) * bit (u.marker i t b)) ↔ location u i := by
  constructor
  · intro v s c e
    rw [weight u i s c h e (fun b => (↑b.val.succ:ℝ))] at v
    apply Fin.ext
    exact Nat.succ.inj (Nat.cast_injective (R:=ℝ) v)
  · intro v
    exact (weighted u i h v (fun b => (↑b.val.succ:ℝ))).symm

def factor (d : Input p) (u : PortPlan p) (i : Ship p) :=
  bit (d.shoreReady i) * (∑ t, ∑ b,
    if d.shoreAvailable b = true ∧ u.marker i t b = true then (1:ℝ) else 0)
def hour (d : Input p) (u : PortPlan p) (i : Ship p) (r : Response p i) (t : Hour p) :=
  if r.powerHour t = true ∧ u.start i ≤ (t.val:ℝ) ∧ (t.val:ℝ) < u.finish i then factor d u i else 0
theorem shore (d : Input p) (u : PortPlan p) (i : Ship p) (y : Response p i) (t : Hour p)
    (h : one u i) (e : location u i) : hour d u i y t = shoreHour d u i y t := by
  have w (a b : Bool) : (if a = true ∧ b = true then (1:ℝ) else 0) = bit a * bit b := by
    cases a <;> cases b <;> simp [bit]
  unfold hour factor shoreHour
  simp only [w]
  rw [weighted u i h e (fun b => bit (d.shoreAvailable b))]
  cases d.shoreReady i <;> cases d.shoreAvailable (u.berth i) <;>
    cases y.powerHour t <;> simp [bit]

theorem sail (a v m b f l : ℝ) : ((v/a)^3*m + b) * (f*l/v) = f*(m*(v/a)^3 + b)*l/v := by ring
theorem rate (f h θ δ : ℝ) :
    f*(1-(1-δ)*(if h ≥ θ then 1 else 0)) = if h < θ then f else δ*f := by
  by_cases e : h < θ
  · simp [e,not_le.mpr e]
  · simp [e,le_of_not_gt e,mul_comm]

def lower (d : Input p) (x : Plan p) : Prop :=
  ∀ r : Fin p.owners,
    (∀ i, d.company i = r → responseOk d x.port i (x.response i)) ∧
    ∀ z : Plan p, (∀ i, d.company i = r → responseOk d x.port i (z.response i)) →
      ownerBill d x.port x.response r ≤ ownerBill d x.port z.response r

theorem response (d : Input p) (x : Plan p) :
    feasible d x ↔ portOk d x.port ∧ lower d x := by
  constructor
  · rintro ⟨u,v,w⟩; exact ⟨u,fun r => ⟨fun i _ => v i,fun z => w r z.response⟩⟩
  · rintro ⟨u,v⟩; exact ⟨u,fun i => (v (d.company i)).1 i rfl,fun r y => (v r).2 ⟨x.port,y⟩⟩
theorem approach (d : Input p) (x : Plan p) (h : ∀ i, one x.port i)
    (e : ∀ i, location x.port i) :
    (∀ r : Fin p.owners,
      let y := fun z : Plan p => fun i => ∑ t, hour d x.port i (z.response i) t
      let admiss := fun z : Plan p => ∀ i, d.company i = r →
        (∀ g, d.minSpeed i g ≤ (z.response i).speed g ∧ (z.response i).speed g ≤ d.maxSpeed i g) ∧
        0 ≤ arrival d i (z.response i) ∧ arrival d i (z.response i) ≤ x.port.start i ∧
          y z i ≤ x.port.finish i - x.port.start i
      let bill := fun z : Plan p => ∑ i, if d.company i = r then
        (∑ g, let v := (z.response i).speed g
              ((v/d.scaleSpeed i)^3*d.mainFuel i g+d.auxFuel i g)*(d.fuelPrice i g*d.distance i g/v)) +
        (d.portFuelRate i * (x.port.start i - arrival d i (z.response i)) +
        (d.portFuelRate i * (x.port.finish i - x.port.start i - y z i) +
        ((∑ t, d.tariff t*d.electricPower i*hour d x.port i (z.response i) t) +
         d.baseFee i * (1-(1-d.discount)*(if y z i ≥ d.threshold then 1 else 0))))) else 0
      admiss x ∧ ∀ z, admiss z → bill x ≤ bill z) ↔ lower d x := by
  have eq (i : Ship p) (z : Response p i) (t : Hour p) := shore d x.port i z t (h i) (e i)
  simp only [lower,ownerBill,companyCost,responseOk,eq,rate,sail,add_assoc]
theorem cw (d : Input p) (u : PortPlan p) (h : canonical d u) (i : Ship p) (t : Hour p)
    (q : Count p) : (if d.allowed i q = true ∧ u.crane i t q = true then (1:ℝ) else 0) =
                    bit (u.crane i t q) := by
  cases e : d.allowed i q
  · simp [bit,h i t q e]
  · simp [bit]
theorem wh (d : Input p) (u : PortPlan p) (h : canonical d u) (i : Ship p) (t : Hour p) :
    (∑ q, bit (u.crane i t q)) = craneHours d u i t := by
  refine Finset.sum_congr rfl ?_
  intro q _
  cases e : d.allowed i q
  · simp [bit,h i t q e]
  · simp
theorem wc (d : Input p) (u : PortPlan p) (h : canonical d u) (i : Ship p) (t : Hour p) :
    (∑ q, (↑q.val.succ:ℝ)*bit (u.crane i t q)) = cranes d u i t := by
  refine Finset.sum_congr rfl ?_
  intro q _
  cases e : d.allowed i q
  · simp [bit,h i t q e]
  · simp
theorem constraints (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ feasible d x ∧ canonical d x.port := by
  rw [response]
  have idx (i : Ship p) (o : one x.port i) := index x.port i o
  have act (t : Hour p) : (↑t.val.succ:ℝ) = t.val+1 := by simp
  dsimp only [submitted]
  simp only [one_div]
  constructor
  · rintro ⟨times,m,b,len,addr,order,off,exclusive,tot,hours,work,up,lo,resp⟩
    have position (i : Ship p) := (idx i (m i)).mp (addr i)
    refine ⟨⟨?_,(approach d x m position).mp resp⟩,off⟩
    simp only [cw d x.port off,mark,wh d x.port off,wc d x.port off] at exclusive tot hours work up lo
    refine ⟨fun i => ⟨(times i).1,(times i).2.1,(times i).2.2,m i,position i⟩,len,b,?_,tot,
      fun i => ⟨hours i,work i⟩,fun i t => ⟨?_,lo i t⟩,fun i j c s t ne st => order i j c s t ⟨ne,st⟩⟩
    · intro t q
      by_cases e : ∃ i, d.allowed i q = true
      · exact exclusive t q e
      · push_neg at e
        have z (i : Ship p) := off i t q (by simpa using e i)
        simp [z,bit]
    · simpa only [act] using up i t
  · rintro ⟨⟨⟨a,l,b,exclusive,tot,work,w,order⟩,resp⟩,off⟩
    have m (i : Ship p) : one x.port i := (a i).2.2.2.1
    have position (i : Ship p) : location x.port i := (a i).2.2.2.2
    refine ⟨fun i => ⟨(a i).1,(a i).2.1,(a i).2.2.1⟩,m,b,l,
      fun i => (idx i (m i)).mpr (position i),fun i j c s t h => order i j c s t h.1 h.2,off,
      ?_,?_,?_,?_,?_,?_,(approach d x m position).mpr resp⟩
    all_goals simp only [cw d x.port off,mark,wh d x.port off,wc d x.port off]
    · exact fun t q _ => exclusive t q
    · exact tot
    · exact fun i => (work i).1
    · exact fun i => (work i).2
    · intro i t; simpa only [act] using (w i t).1
    · exact fun i t => (w i t).2
theorem cost (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [mark]
  ring
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with observe := clean}
abbrev candGraph (p : Parameter) := submitted p
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨clean d x,(constraints d _).mpr ⟨project d x hx,canon d x⟩,rfl,cost d (clean d x)⟩
  · intro d ok x hx
    have h := (constraints d _).mp hx
    exact ⟨x,h.1,undo d x h.2,(cost d x).symm⟩
abbrev sample : Parameter := ⟨1,1,1,1,1,fun _ => 0⟩
def sampleD : Input sample :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,1,fun _ _ => false,fun _ => 1,fun _ => 1,
   fun _ => 0,fun _ => false,fun _ => false,fun _ => false,
   fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,
   fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,1,1⟩
def sampleX : Plan sample :=
  ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ _ => true,fun _ _ _ => true⟩,
   fun _ => ⟨fun _ => 1,fun _ => false⟩⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model sample) (b:=submitted sample) sampleD sampleX ?_ ?_ ?_ (h sample)
  · norm_num [model,legal,sampleD]
  · change feasible sampleD sampleX
    norm_num [feasible,portOk,responseOk,craneHours,cranes,bit,ownerBill,companyCost,shoreHour,arrival,
      sampleD,sampleX,sample,Ship,Hour,Berth,Count,Fin.sum_univ_one,Fin.sum_univ_zero,Fin.forall_fin_succ]
  · rintro ⟨y,hy,hp,_⟩
    change y = sampleX at hp
    subst y
    have e := ((constraints sampleD sampleX).mp hy).2 0 0 0 rfl
    contradiction
end
end CraneOptions
#print axioms CraneOptions.canon
#print axioms CraneOptions.undo
#print axioms CraneOptions.project
#print axioms CraneOptions.weight
#print axioms CraneOptions.index
#print axioms CraneOptions.shore
#print axioms CraneOptions.approach
#print axioms CraneOptions.constraints
#print axioms CraneOptions.cost
#print axioms CraneOptions.operational
#print axioms CraneOptions.separation
