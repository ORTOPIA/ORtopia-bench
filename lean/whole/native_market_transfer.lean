import WholeReference
import NativeTransfer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
open WholeReference
open scoped BigOperators Classical
namespace NativeMarket
noncomputable section
theorem zonalNodes {G C Z : Type} (ug : G→Z) (uc : C→Z) :
    ∃ (zg : G→Z) (zc : C→Z) (area : Z→Z), (∀ g,area (zg g)=ug g) ∧ (∀ c,area (zc c)=uc c) :=
  ⟨ug,uc,id,fun _=>rfl,fun _=>rfl⟩
theorem membership {A B : Type} (m : A→B→Prop) (h : ∀ a,∃! b,m a b) :
    ∃ f : A→B,∀ a b,m a b ↔ f a=b := by
  choose f hf using fun a=>(h a).exists
  exact ⟨f,fun a b=>⟨fun e=>(h a).unique (hf a) e,fun e=>e ▸ hf a⟩⟩
theorem slowIndex {S G : Type} (f : S→G) (inj : Function.Injective f) :
    ∃ e : S ≃ {g : G // ∃ s,f s=g},∀ s,(e s).val=f s := by
  let g (s : S) : {u : G // ∃ t,f t=u} := ⟨f s,⟨s,rfl⟩⟩
  have bij : Function.Bijective g := ⟨fun _ _ h=>inj (congrArg Subtype.val h),
    fun ⟨_,s,h⟩=>⟨s,Subtype.ext h⟩⟩
  exact ⟨Equiv.ofBijective g bij,fun _=>rfl⟩
theorem slowSum {p} (d : Input p) (f : Gen p→ℝ) :
  (∑ s : {g : Gen p // d.slow g=true},f s.val) = ∑ g,if d.slow g=true then f g else 0 := by
  calc _ = ∑ i ∈ Finset.univ.filter (fun g=>d.slow g=true),f i := by
            symm;apply Finset.sum_subtype;simp
       _ = _ := Finset.sum_filter _ _
theorem buckets {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (owner : A→B) (val : A→ℝ) (use : B→Prop) [DecidablePred use] :
    (∑ b,if use b then ∑ a,if owner a=b then val a else 0 else 0)=
    ∑ a,if use (owner a) then val a else 0 := by
  have row (b : B) : (if use b then ∑ a,if owner a=b then val a else 0 else 0)=
      ∑ a,if owner a=b then (if use b then val a else 0) else 0 := by by_cases h:use b <;> simp [h]
  simp_rw [row];rw [Finset.sum_comm]
  simp
theorem paidAtZone {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq Z]
    (loc : A→Z) (price : Z→ℝ) (load : A→ℝ) :
    (∑ z,price z*(∑ a,if loc a=z then load a else 0))=∑ a,price (loc a)*load a := by
  simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
  simp [mul_ite]
def block {p} (d : Input p) (x : Decision p) (s : {g : Gen p // d.slow g=true}) := bit (x.parent s.val)
def nativeObj {p} (d : Input p) (x : Decision p) :=
  (∑ s : {g : Gen p // d.slow g=true},d.parentCost s.val*block d x s)+
  (∑ i,d.bidPrice i*d.bidVolume i*x.production i)+(∑ c,d.demandPrice c*d.demand c*x.demandResponse c)+
  ∑ r,d.reservePrice r*d.reserveVolume r*x.reserveResponse r
theorem objEq {p} (d : Input p) (x : Decision p) : nativeObj d x=objective d x := by
  unfold nativeObj block objective
  rw [slowSum d (fun g=>d.parentCost g*bit (x.parent g))]
def part {p} (d : Input p) (x : Decision p) (g : Gen p) :=
  if d.slow g then d.minPower g*bit (x.parent g) else 0
def nativeNet {p} (d : Input p) (x : Decision p) (z : Zone p) :=
  (∑ g,if d.zone (d.genNode g)=z then (part d x g+forGen d g (fun i=>d.bidVolume i*x.production i)) else 0)-
  ∑ c,if d.zone (d.consumerNode c)=z then d.demand c*(1-x.demandResponse c) else 0
theorem netEq {p} (d : Input p) (x : Decision p) (z : Zone p) : nativeNet d x z=net d x z := by
  unfold nativeNet net
  congr 1
  have splitRow (g : Gen p) : (if d.zone (d.genNode g)=z then
      (part d x g+forGen d g (fun i=>d.bidVolume i*x.production i)) else 0) =
      (if d.slow g=true ∧ d.zone (d.genNode g)=z then d.minPower g*bit (x.parent g) else 0)+
      (if d.zone (d.genNode g)=z then forGen d g (fun i=>d.bidVolume i*x.production i) else 0) := by
    cases h:d.slow g <;> by_cases e:d.zone (d.genNode g)=z <;> simp [e,h,part]
  simp_rw [splitRow];rw [Finset.sum_add_distrib]
  unfold forGen
  rw [buckets d.owner (fun i=>d.bidVolume i*x.production i) (fun g=>d.zone (d.genNode g)=z)]
def support {p} (d : Input p) (x : Decision p) :=
  nativeObj d x ≤ (∑ z,x.price z*(∑ c,if d.zone (d.consumerNode c)=z then d.demand c else 0))+
    (∑ r,d.reserveVolume r*x.reservePrice r)-
    (((∑ s : {g : Gen p // d.slow g=true},x.genSurplus s.val)-
    (∑ g,if d.slow g then 0 else forGen d g x.bidSurplus+x.offerSurplus g))+
    (∑ g,d.totalPower g*x.capacityDual g)+(∑ c,x.consumerSurplus c)+
    (∑ r,x.reserveSurplus r)+∑ f,d.facetBound f*x.facetDual f)
theorem supportIff {p} (d : Input p) (x : Decision p) : support d x ↔ pricingSupport d x := by
  unfold support pricingSupport
  rw [objEq,paidAtZone (fun c=>d.zone (d.consumerNode c)) x.price d.demand,slowSum d x.genSurplus]
def unitRows {p} (d : Input p) (x : Decision p) (g : Gen p) :=
  0≤x.offered g ∧ 0≤x.offerSurplus g ∧ 0≤x.capacityDual g ∧
  d.reserveOffer g*(x.reservePrice (d.area g)-x.capacityDual g)≤x.offerSurplus g ∧
  (if d.slow g then
    0≤x.genSurplus g ∧ x.offered g≤bit (x.parent g) ∧
    d.minPower g*bit (x.parent g)+(forGen d g (fun i=>d.bidVolume i*x.production i)+d.reserveOffer g*x.offered g)≤d.totalPower g ∧
    d.minPower g*x.price (d.zone (d.genNode g))+forGen d g x.bidSurplus+x.offerSurplus g-
      (d.minPower g*x.capacityDual g+d.parentCost g+d.bigM g*(1-bit (x.parent g)))≤x.genSurplus g
  else x.parent g=false ∧ x.genSurplus g=0 ∧ x.offered g≤1 ∧
    forGen d g (fun i=>d.bidVolume i*x.production i)+d.reserveOffer g*x.offered g≤d.totalPower g)
theorem unitIff {p} (d : Input p) (x : Decision p) (g : Gen p) :
    unitRows d x g ↔ genOk d x g ∧ (d.slow g=false → x.genSurplus g=0) := by
  unfold unitRows genOk
  cases d.slow g <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
    eq_self, true_implies,false_implies,and_true]
  · constructor
    · rintro ⟨a,b,c,d1,hp,zero,w,cap⟩;exact ⟨⟨a,b,c,zero.ge,d1,hp,w,cap⟩,zero⟩
    · rintro ⟨⟨a,b,c,_,d1,hp,w,cap⟩,zero⟩;exact ⟨a,b,c,d1,hp,zero,w,cap⟩
  · simp [sub_add_eq_sub_sub,and_assoc,and_left_comm,and_comm]
def rows {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ g, unitRows d x g) ∧
  (∀ i, let g := d.owner i
        0 ≤ x.production i ∧ x.production i ≤ (if d.slow g then bit (x.parent g) else 1) ∧
        0 ≤ x.bidSurplus i ∧ d.bidVolume i * (x.price (d.zone (d.genNode g)) - x.capacityDual g -
          d.bidPrice i) ≤ x.bidSurplus i) ∧
  (∀ c, 0 ≤ x.demandResponse c ∧ x.demandResponse c ≤ 1 ∧ 0 ≤ x.consumerSurplus c ∧
    d.demand c * (x.price (d.zone (d.consumerNode c)) - d.demandPrice c) ≤ x.consumerSurplus c) ∧
  (∀ r, 0 ≤ x.reserveResponse r ∧ x.reserveResponse r ≤ 1 ∧ 0 ≤ x.reservePrice r ∧ 0 ≤ x.reserveSurplus r ∧
    d.reserveVolume r * (1-x.reserveResponse r) ≤
      (∑ g, if d.area g = r then d.reserveOffer g * x.offered g else 0) ∧
    d.reserveVolume r * (x.reservePrice r - d.reservePrice r) ≤ x.reserveSurplus r) ∧
  (∀ z, x.netExport z = nativeNet d x z ∧
    x.price z + x.balanceDual + (∑ f, d.facetCoef f z * x.facetDual f) = 0) ∧
  (∑ z, x.netExport z) = 0 ∧
  (∀ f, 0 ≤ x.facetDual f ∧ (∑ z, d.facetCoef f z * x.netExport z) ≤ d.facetBound f) ∧ support d x


def clean {p} (d : Input p) (x : Decision p) : Decision p :=
  {x with genSurplus:= fun g=>if d.slow g then x.genSurplus g else 0}
theorem pad {p} (d : Input p) (x : Decision p) (hx : feasible d x) : feasible d (clean d x) := by
  obtain ⟨hg,hb,hc,hr,hz,he,hf,hs⟩:=hx
  refine ⟨?_,hb,hc,hr,hz,he,hf,?_⟩
  · intro g;have e:=hg g
    cases h:d.slow g <;> simp [genOk,clean,h] at e ⊢ <;> tauto
  · have stay (g : Gen p) : (if d.slow g=true then (clean d x).genSurplus g else 0)=
        (if d.slow g=true then x.genSurplus g else 0) := by cases e:d.slow g <;> simp [clean,e]
    unfold pricingSupport at hs ⊢
    simp only [stay]
    exact hs
theorem rowsIff {p} (d : Input p) (x : Decision p) :
    rows d x ↔ feasible d x ∧ ∀ g,d.slow g=false → x.genSurplus g=0 := by
  unfold rows feasible
  simp only [unitIff,netEq,supportIff,forall_and]
  tauto
def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Decision p
  accepts := fun _=>True
  feasible := rows
  observe := fun _ x=>x.toPlan
  value := nativeObj
  sense := .min
theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) clean (fun _ x=>x) rfl (fun _=>Iff.rfl)
  · intro d _ x hx
    exact ⟨(rowsIff d _).mpr ⟨pad d x hx,fun g h=>by simp [clean,h]⟩,rfl,objEq d (clean d x)⟩
  · intro d _ x hx
    exact ⟨((rowsIff d x).mp hx).1,rfl,(objEq d x).symm⟩
#print axioms wholeCertificate
#print axioms zonalNodes
#print axioms membership
#print axioms slowIndex
#print axioms paidAtZone
#print axioms netEq
#print axioms pad
end
end NativeMarket
