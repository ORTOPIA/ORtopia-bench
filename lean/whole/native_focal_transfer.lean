import WholeReference
import NativeTransfer
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
open WholeReference
open private air road bit from WholeReference
open scoped BigOperators Classical
namespace NativeFocal
noncomputable section
def sqDist {p} (d : Input p) (i j : L p) :=
  (d.xCoord i-d.xCoord j)^2+(d.yCoord i-d.yCoord j)^2
def line {p} (d : Input p) (i j : L p) := Real.sqrt (sqDist d i j)
def axis (a b : ℝ) := if b≤a then a-b else b-a
def street {p} (d : Input p) (i j : L p) := axis (d.xCoord i) (d.xCoord j)+axis (d.yCoord i) (d.yCoord j)

theorem lineUnique {p} (d : Input p) (i j : L p) (v : ℝ) :
    (0≤v ∧ v*v=sqDist d i j) ↔ v=line d i j := by
  have h : 0≤sqDist d i j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have r:=Real.sq_sqrt h
  have pos:=Real.sqrt_nonneg (sqDist d i j)
  unfold line
  constructor
  · rintro ⟨hv,hq⟩
    nlinarith [sq_nonneg (v-Real.sqrt (sqDist d i j))]
  · rintro rfl;exact ⟨pos,by nlinarith⟩

theorem sourceDistance {p} (d : Input p) (i j : L p) : air d i j=line d i j := by
  have ex : ∃ v:ℝ,0≤v ∧ v*v=sqDist d i j := ⟨_,(lineUnique d i j _).mpr rfl⟩
  exact (lineUnique d i j _).mp (Classical.epsilon_spec ex)
theorem axisAbs (a b : ℝ) : axis a b=|a-b| := by
  by_cases h:b≤a
  · simp [axis,h,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [axis,if_neg h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))];ring
theorem sourceStreet {p} (d : Input p) (i j : L p) : street d i j=road d i j := by simp [street,road,axisAbs]

theorem labels {α : Type} [Fintype α] (p : Nat) (rank : α→Fin (p+1))
    (uniq : Function.Injective rank) (size : Fintype.card α = p+1) : Function.Bijective rank := by
  classical
  refine ⟨uniq,?_⟩
  have all : Finset.univ.image rank = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ uniq]
    simp [size]
  intro a
  have mem : a∈Finset.univ.image rank := by rw [all];simp
  obtain ⟨i,_,h⟩:=Finset.mem_image.mp mem;exact ⟨i,h⟩

structure Decision (p : Parameter) where
  assign : L p → L p → Bool
  truck : L p → L p → Bool
  drones : Nat
  order : L p → Nat
def project {p} (x : Decision p) : Plan p := ⟨x.assign,x.truck,x.drones,fun i=>x.order i.succ⟩
def lift {p} (x : Plan p) : Decision p := ⟨x.assign,x.truckArc,x.drones,Fin.cases (motive:=fun _=>Nat) 0 x.order⟩
theorem projectLift {p} (x : Plan p) : project (lift x)=x := by cases x;rfl
theorem liftProject {p} (x : Decision p) (h : x.order 0=0) : lift (project x)=x := by
  cases x with
  | mk a t n o =>
    apply congrArg (Decision.mk a t n)
    funext i
    exact Fin.cases (motive:=fun j=> Fin.cases (motive:=fun _=>Nat) 0 (fun k=>o k.succ) j=o j) h.symm (fun _=>rfl) i

def rows {p} (d : Input p) (x : Decision p) :=
  (∑ j,bit (x.assign j j))≤(d.maxFocal:ℝ) ∧ (∀ i j,bit (x.assign i j)≤bit (x.assign j j)) ∧
  (∀ i,(∑ j,bit (x.assign i j))=1) ∧ x.assign 0 0=true ∧
  (∀ j,(∑ i,bit (x.assign i j))≤(x.drones:ℝ)+1) ∧ x.drones≤d.maxDrones ∧
  (∀ i j,bit (x.assign i j)*line d i j≤d.flightLimit i) ∧
  (∀ i,x.truck i i=false ∧ (∑ j,bit (x.truck i j))=bit (x.assign i i) ∧
    (∑ j,bit (x.truck j i))=bit (x.assign i i)) ∧
  (∀ i : Fin p,1≤x.order i.succ ∧ (x.order i.succ:ℝ)≤(d.maxFocal:ℝ)-1) ∧
  (∀ i j : Fin p,i≠j → (x.order i.succ:ℝ)-x.order j.succ+
    ((d.maxFocal:ℝ)-1)*bit (x.truck i.succ j.succ)+((d.maxFocal:ℝ)-3)*bit (x.truck j.succ i.succ)≤(d.maxFocal:ℝ)-2)

theorem idxBound (a b : ℕ) : (a:ℝ)≤(b:ℝ)-1 ↔ a<b := by
  rw [le_sub_iff_add_le]
  exact_mod_cast (Nat.succ_le_iff : a+1≤b ↔ a<b)

theorem rowsIff {p} (d : Input p) (x : Decision p) : rows d x ↔ (model p).feasible d (project x) := by
  unfold rows model project
  simp only [sourceDistance,idxBound,mul_comm (bit _)]

def value {p} (d : Input p) (x : Decision p) : ℝ :=
  d.droneFixed*(x.drones:ℝ)+2*d.droneMileage*(∑ i,∑ j,bit (x.assign i j)*line d i j)+
  d.truckMileage*(∑ i,∑ j,bit (x.truck i j)*street d i j)

theorem cost {p} (d : Input p) (x : Decision p) : value d x=(model p).value d (project x) := by
  simp only [value,model,project,sourceDistance,sourceStreet,mul_comm (bit _)]

def domain {p} (d : Input p) :=
  (model p).accepts d ∧ ∃ (e r : L p→L p→ℝ),∀ i j,(0≤e i j ∧ e i j*e i j=sqDist d i j) ∧ r i j=street d i j

theorem inputIff {p} (d : Input p) : (model p).accepts d ↔ domain d :=
  ⟨fun hd=>⟨hd,line d,street d,fun i j=>⟨(lineUnique d i j _).mpr rfl,rfl⟩⟩,And.left⟩

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Decision p
  accepts := domain
  feasible := fun d x=>x.order 0=0 ∧ rows d x
  observe := fun _ x=>project x
  value := value
  sense := .min
theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x=>lift x) (fun _ x=>project x) rfl inputIff
  · intro d _ x hx
    have h:=projectLift x
    exact ⟨⟨rfl,(rowsIff d _).mpr (h ▸ hx)⟩,h,(cost d (lift x)).trans (congrArg ((model p).value d) h)⟩
  · intro d _ x hx
    exact ⟨(rowsIff d _).mp hx.2,rfl,(cost d x).symm⟩
#print axioms wholeCertificate
#print axioms labels
#print axioms lineUnique
#print axioms sourceStreet
#print axioms liftProject
end
end NativeFocal
