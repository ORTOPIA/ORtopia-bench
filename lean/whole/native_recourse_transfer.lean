import WholeReference
import NativeTransfer
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open WholeReference
open private admissible low high bit validCall callCost billCost maximumValue minimumValue worstBill bestCall from WholeReference
open scoped BigOperators Classical
namespace NativeRecourse
noncomputable section
def fee {p} (d : Input p) (s : S p) (n : Nat) := |((n:ℝ)-d.forecast s)/d.deviation s|
def ok {p} (d : Input p) (s : S p) (n : Nat) := (d.deviation s=0 → (n:ℝ)=d.forecast s) ∧ fee d s n≤1
def grid {p} (d : Input p) (n : Demand p) := (∀ s,ok d s (n s)) ∧ (∑ s,fee d s (n s))≤d.budget
theorem sumLE {A : Type} [DecidableEq A] (s : Finset A) (f g : A→ℝ) (h : ∀ a∈s,f a≤g a) :
    s.sum f≤s.sum g := by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>rw [Finset.sum_insert ha,Finset.sum_insert ha];exact add_le_add (h a (by simp)) (ih (fun b hb=>h b (by simp [hb])))
theorem gridIff {p} (d : Input p) (n : Demand p) : grid d n ↔ admissible d n := by
  constructor
  · rintro ⟨limits,budget⟩
    refine ⟨fun s=>((n s:ℝ)-d.forecast s)/d.deviation s,fun s=>⟨?_,(limits s).2⟩,budget⟩
    by_cases e:d.deviation s=0
    · simp [e,(limits s).1 e]
    · field_simp
  · rintro ⟨f,h,budget⟩
    have bound (s) : fee d s (n s)≤|f s| := by
      by_cases e:d.deviation s=0
      · simp [fee,e]
      · simp [fee,(h s).1,e]
    refine ⟨fun s=>⟨fun e=>by simpa [e] using (h s).1,(bound s).trans (h s).2⟩,?_⟩
    exact (sumLE _ _ _ (fun s _=>bound s)).trans budget
def oneStep (a b : Nat) := if a<b then a+1 else a-1
def gap (a b : Nat) := a-b+(b-a)
def lengthTo {p} (a b : Demand p) := ∑ s,gap (a s) (b s)
theorem sumOne {A M : Type} [DecidableEq A] [AddCommMonoid M] [Fintype A] (i : A) (f : A→M) :
    (∑ j,f j)=(∑ j ∈ Finset.univ.erase i,f j)+f i := (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
theorem distanceFalls {p} (a b : Demand p) (s : S p) (ne : a s≠b s) :
    lengthTo (Function.update a s (oneStep (a s) (b s))) b < lengthTo a b := by
  unfold lengthTo
  rw [sumOne s,sumOne s (fun i=>gap (a i) (b i))]
  have off : (∑ j∈Finset.univ.erase s,gap (Function.update a s (oneStep (a s) (b s)) j) (b j))=
      ∑ j∈Finset.univ.erase s,gap (a j) (b j) := by
    apply Finset.sum_congr rfl;intro j hj;simp [Function.update,(Finset.mem_erase.mp hj).1]
  rw [off,add_lt_add_iff_left]
  have atS : Function.update a s (oneStep (a s) (b s)) s=oneStep (a s) (b s) := by simp [Function.update]
  rw [atS];by_cases lt:a s<b s <;> simp [oneStep,gap,lt] <;> omega
theorem intermediate {p} (d : Input p) (s : S p) {a b : Nat} (ne : a≠b)
    (dev : 0≤d.deviation s) (ha : ok d s a) (hb : ok d s b) (le : fee d s b≤fee d s a) :
    ok d s (oneStep a b) ∧ fee d s (oneStep a b)≤fee d s a := by
  have nz : d.deviation s≠0 := by
    intro e
    have eqn:=(ha.1 e).trans (hb.1 e).symm
    exact ne (by exact_mod_cast eqn)
  have pos := lt_of_le_of_ne dev (Ne.symm nz)
  have rhs : |(b:ℝ)-d.forecast s|≤|(a:ℝ)-d.forecast s| := by
    unfold fee at le
    apply (div_le_div_right pos).mp
    simpa [abs_div,abs_of_pos pos] using (show |((b:ℝ)-d.forecast s)/d.deviation s|≤|((a:ℝ)-d.forecast s)/d.deviation s| from le)
  have enda:=abs_le.mp (le_refl |(a:ℝ)-d.forecast s|)
  have endb:=abs_le.mp rhs
  have mid : |((oneStep a b:Nat):ℝ)-d.forecast s|≤|(a:ℝ)-d.forecast s| := by
    apply abs_le.mpr
    by_cases h:a<b
    · have a1 : a≤oneStep a b := by simp [oneStep,h]
      have b1 : oneStep a b≤b := by simp [oneStep,h];omega
      have ca : (a:ℝ)≤(oneStep a b:ℝ):=by exact_mod_cast a1
      have cb : (oneStep a b:ℝ)≤(b:ℝ):=by exact_mod_cast b1
      constructor <;> linarith [enda.1,endb.2]
    · have a1 : oneStep a b≤a := by simp [oneStep,h]
      have b1 : b≤oneStep a b := by simp [oneStep,h];omega
      have ca : (oneStep a b:ℝ)≤(a:ℝ):=by exact_mod_cast a1
      have cb : (b:ℝ)≤(oneStep a b:ℝ):=by exact_mod_cast b1
      constructor <;> linarith [endb.1,enda.2]
  have feeLe : fee d s (oneStep a b)≤fee d s a := by
    unfold fee;rw [abs_div,abs_div];exact div_le_div_of_nonneg_right mid (abs_nonneg _)
  exact ⟨⟨fun e=>False.elim (nz e),feeLe.trans ha.2⟩,feeLe⟩
def near {p} (a b : Demand p) := ∃ s, (a s+1=b s ∨ b s+1=a s) ∧ ∀ j,j≠s → a j=b j
theorem tableComplete {p} (d : Input p) (dev : ∀ s,0≤d.deviation s) (listed : Demand p→Prop)
    (isGrid : ∀ n,listed n→grid d n) (nonempty : ∃ n,listed n)
    (closed : ∀ a b,listed a→grid d b→near a b→listed b) :
    ∀ n,listed n ↔ admissible d n := by
  classical
  have symmetric {a b : Demand p} (h : near a b) : near b a := by
    obtain ⟨s,eqn,rest⟩:=h
    exact ⟨s,eqn.symm,fun j h=> (rest j h).symm⟩
  have step {a b : Demand p} (ha : grid d a) (hb : grid d b) (s) (ne : a s≠b s) (cheaper : fee d s (b s)≤fee d s (a s)) :
      ∃ m,grid d m ∧ near a m ∧ lengthTo m b < lengthTo a b := by
    let z:=oneStep (a s) (b s)
    let m:=Function.update a s z
    have mid:=intermediate d s ne (dev s) (ha.1 s) (hb.1 s) cheaper
    have okm (j) : ok d j (m j) := by
      by_cases eqn:j=s
      · subst j;simpa [m,z] using mid.1
      · simpa [m,Function.update,eqn] using ha.1 j
    have budget : (∑ j,fee d j (m j))≤ ∑ j,fee d j (a j) := by
      apply sumLE;intro j _
      by_cases eqn:j=s
      · subst j;simpa [m,z] using mid.2
      · simp [m,Function.update,eqn]
    refine ⟨m,⟨okm,budget.trans ha.2⟩,⟨s,?_,?_⟩,distanceFalls a b s ne⟩
    · have atS : m s=z := by simp [m,Function.update]
      rw [atS];by_cases lt:a s<b s
      · simp [z,oneStep,lt]
      · simp [z,oneStep,lt];omega
    · intro j h;simp [m,Function.update,h]
  have comm (a b : Demand p) : lengthTo a b=lengthTo b a := by
    unfold lengthTo gap;apply Finset.sum_congr rfl;intro j _;omega
  have invariant (k : Nat) : ∀ a b : Demand p,lengthTo a b=k → grid d a → grid d b → (listed a ↔ listed b) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hk ha hb
      by_cases e:a=b
      · subst b;rfl
      · obtain ⟨s,ne⟩ : ∃ s,a s≠b s := by by_contra! nh;exact e (funext nh)
        have link {u v : Demand p} (gu : grid d u) (gv : grid d v) (hD : lengthTo u v=k)
            (nq : u s≠v s) (cheaper : fee d s (v s)≤fee d s (u s)) : listed u ↔ listed v := by
          obtain ⟨m,gm,nm,small⟩:=step gu gv s nq cheaper
          have nearIff : listed u ↔ listed m := ⟨fun h=>closed u m h gm nm,fun h=>closed m u h gu (symmetric nm)⟩
          exact nearIff.trans (ih (lengthTo m v) (small.trans_eq hD) m v rfl gm gv)
        rcases le_total (fee d s (b s)) (fee d s (a s)) with le|le
        · exact link ha hb hk ne le
        · exact (link hb ha ((comm b a).trans hk) (Ne.symm ne) le).symm
  intro n;constructor
  · intro l;exact (gridIff d n).mp (isGrid n l)
  · intro h
    obtain ⟨a,la⟩:=nonempty
    exact (invariant _ a n rfl (isGrid a la) ((gridIff d n).mpr h)).mp la
theorem finiteDemand {p} (d : Input p) (hd : (model p).accepts d) : Finite {n : Demand p // admissible d n} := by
  classical
  choose cap hcap using fun s=>exists_nat_gt (d.forecast s+d.deviation s)
  have lt (n : {n : Demand p // admissible d n}) (s) : n.val s<cap s := by
    obtain ⟨f,hs,_⟩:=n.property
    obtain ⟨e,b⟩:=hs s
    have nn:=(hd.2.2.2.2.2.2.1 s).2
    have upper:=(abs_le.mp b).2
    have bound : (n.val s:ℝ)<cap s := by nlinarith only [e,hcap s,mul_nonneg nn (sub_nonneg.mpr upper)]
    exact_mod_cast bound
  let code (n : {n : Demand p // admissible d n}) (s) : Fin (cap s) := ⟨n.val s,lt n s⟩
  apply Finite.of_injective code
  intro a b e
  exact Subtype.ext (funext (fun s=>congrArg Fin.val (congrFun e s)))
def hours {p} (d : Input p) (x : Plan p) (q : Call p) (s : S p) :=
  ∑ i,(d.regularHours*bit (x.regular i s)+d.callHours*bit (q i s))
def feeAt (o i h b : ℝ) := o*max (b-h) 0+i*max (h-b) 0
def endFee (o i h lo hi : ℝ) := max (o*max (hi-h) 0) (i*max (h-lo) 0)
theorem endpoint (o i h lo hi : ℝ) (o0 : 0≤o) (i0 : 0≤i) (order : lo≤hi) :
    (∀ b,lo≤b → b≤hi → feeAt o i h b≤endFee o i h lo hi) ∧
    ∃ b,lo≤b ∧ b≤hi ∧ feeAt o i h b=endFee o i h lo hi := by
  have bound (b) (l:lo≤b) (u:b≤hi) : feeAt o i h b≤endFee o i h lo hi := by
    unfold feeAt endFee
    rcases le_total b h with e|e
    · rw [max_eq_right (sub_nonpos.mpr e),mul_zero,zero_add]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) i0).trans (le_max_right _ _)
    · rw [max_eq_right (sub_nonpos.mpr e),mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) o0).trans (le_max_left _ _)
  refine ⟨bound,?_⟩
  rcases le_total (o*max (hi-h) 0) (i*max (h-lo) 0) with le|le
  · refine ⟨lo,le_rfl,order,le_antisymm (bound _ le_rfl order) ?_⟩
    unfold feeAt endFee;rw [max_eq_right le];linarith [mul_nonneg o0 (le_max_right (lo-h) 0)]
  · refine ⟨hi,order,le_rfl,le_antisymm (bound _ order le_rfl) ?_⟩
    unfold feeAt endFee;rw [max_eq_left le];linarith [mul_nonneg i0 (le_max_right (h-hi) 0)]
def charge {p} (d : Input p) (x : Plan p) (q : Call p) (n : Demand p) :=
  ∑ s,endFee d.overtime d.idleTime (hours d x q s) (low d n s) (high d n s)
theorem worstEq {p} (d : Input p) (hd : (model p).accepts d) (x : Plan p) (q : Call p)
    (n : Demand p) (hn : admissible d n) : worstBill d x q n=charge d x q n := by
  let set ofVal := ∃ b : Bill p,(∀ s,low d n s≤b s ∧ b s≤high d n s) ∧ ofVal=billCost d x q b
  have cert (s) := endpoint d.overtime d.idleTime (hours d x q s) (low d n s) (high d n s)
    hd.2.2.2.2.1 hd.2.2.2.2.2.1 (hd.2.2.2.2.2.2.2.2.2.2 n hn s).2
  choose b bl bh be using fun s=>(cert s).2
  have witness : set (charge d x q n) := ⟨b,fun s=>⟨bl s,bh s⟩,
    Finset.sum_congr rfl (fun s _=>(be s).symm)⟩
  have upper (v) (hv : set v) : v≤charge d x q n := by
    obtain ⟨a,ha,rfl⟩:=hv
    exact sumLE _ _ _ (fun s _=>(cert s).1 (a s) (ha s).1 (ha s).2)
  have att := Classical.epsilon_spec (p:=fun v=>set v ∧ ∀ z,set z→z≤v) ⟨_,witness,upper⟩
  exact le_antisymm (upper _ att.1) (att.2 _ witness)
theorem maxRecord {A : Type} [Fintype A] [Nonempty A] (f : A→ℝ) :
    ∃ i,∀ j,f j≤f i := by
  classical
  let vals:=Finset.univ.image f
  have nz : vals.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  obtain ⟨i,_,eqn⟩:=Finset.mem_image.mp (Finset.max'_mem vals nz)
  exact ⟨i,fun j=>eqn ▸ Finset.le_max' vals (f j) (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩
theorem minRecord {A : Type} [Fintype A] [Nonempty A] (f : A→ℝ) : ∃ i,∀ j,f i≤f j := by
  obtain ⟨i,hi⟩:=maxRecord (fun i=> -f i)
  exact ⟨i,fun j=>le_of_neg_le_neg (hi j)⟩
theorem zeroCall {p} (d : Input p) (x : Plan p) : validCall d x (fun _ _=>false) := by
  unfold validCall bit
  simp only [Bool.false_eq_true,ite_false,Finset.sum_const_zero]
  refine ⟨fun i _=>?_,fun i j _=>?_,fun _=>by norm_num⟩
  · cases x.onCall i <;> norm_num
  · cases d.priority i j <;> norm_num
def cost {p} (d : Input p) (x : Plan p) (q : Call p) (n : Demand p) := callCost d x q+charge d x q n
theorem optimumCall {p} (d : Input p) (hd : (model p).accepts d) (x : Plan p) (n : Demand p)
    (hn : admissible d n) : ∃ q,validCall d x q ∧ cost d x q n=bestCall d x n ∧
      ∀ a,validCall d x a → cost d x q n≤cost d x a n := by
  classical
  let A:={a : Call p // validCall d x a}
  letI : Nonempty A := ⟨⟨_,zeroCall d x⟩⟩
  obtain ⟨q,hq⟩:=minRecord (A:=A) (fun a=>cost d x a.val n)
  let set (v : ℝ) := ∃ a,validCall d x a ∧ v=callCost d x a+worstBill d x a n
  have witness : set (cost d x q.val n) := ⟨_,q.property,by rw [worstEq d hd _ _ _ hn];rfl⟩
  have below (z) (hz : set z) : cost d x q.val n≤z := by
    obtain ⟨a,h,rfl⟩:=hz;rw [worstEq d hd _ _ _ hn];exact hq ⟨a,h⟩
  have cert:=Classical.epsilon_spec (p:=fun v=>set v ∧ ∀ z,set z→v≤z) ⟨_,witness,below⟩
  exact ⟨q.val,q.property,le_antisymm (below _ cert.1) (cert.2 _ witness),fun a h=>hq ⟨a,h⟩⟩
def extrema {p} (d : Input p) (x : Plan p) (v : ℝ) :=
  ∃ selection : Demand p→Call p,
    (∀ n,admissible d n→validCall d x (selection n) ∧
       ∀ q,validCall d x q→cost d x (selection n) n≤cost d x q n) ∧
    (∀ n,admissible d n→cost d x (selection n) n≤v) ∧
    ∃ n,admissible d n ∧ v=cost d x (selection n) n
theorem exactValue {p} (d : Input p) (hd : (model p).accepts d) (x : Plan p) (v : ℝ) :
    extrema d x v ↔ v=(model p).value d x := by
  classical
  let B:={n : Demand p // admissible d n}
  letI : Nonempty B := by obtain ⟨n,hn⟩:=hd.2.2.2.2.2.2.2.2.2.1;exact ⟨⟨n,hn⟩⟩
  letI : Finite B:=finiteDemand d hd
  letI : Fintype B:=Fintype.ofFinite _
  obtain ⟨nMax,top⟩:=maxRecord (A:=B) (fun n=>bestCall d x n.val)
  let set (z : ℝ) := ∃ n,admissible d n ∧ z=bestCall d x n
  have present : set (bestCall d x nMax.val) := ⟨_,nMax.property,rfl⟩
  have cover (z) (hz : set z) : z≤bestCall d x nMax.val := by obtain ⟨n,hn,rfl⟩:=hz;exact top ⟨n,hn⟩
  have cert:=Classical.epsilon_spec (p:=fun v=>set v ∧ ∀ z,set z→z≤v) ⟨_,present,cover⟩
  have valEq : (model p).value d x=bestCall d x nMax.val := le_antisymm (cover _ cert.1) (cert.2 _ present)
  rw [valEq]
  constructor
  · rintro ⟨sel,minim,upper,n,hn,att⟩
    have same (j) (hj : admissible d j) : cost d x (sel j) j=bestCall d x j := by
      obtain ⟨q,hq,vq,low⟩:=optimumCall d hd x j hj
      exact (le_antisymm ((minim j hj).2 q hq) (low _ (minim j hj).1)).trans vq
    exact le_antisymm (att ▸ (same n hn).symm ▸ top ⟨n,hn⟩)
      ((same _ nMax.property) ▸ upper _ nMax.property)
  · rintro rfl
    choose sel ok val low using fun n : B=>optimumCall d hd x n.val n.property
    let f (n : Demand p) : Call p := if hn:admissible d n then sel ⟨n,hn⟩ else fun _ _=>false
    have eqn (j) (h : admissible d j) : f j=sel ⟨j,h⟩ := dif_pos h
    refine ⟨f,?_,?_,nMax.val,nMax.property,?_⟩
    · intro n hn;rw [eqn n hn];exact ⟨ok ⟨n,hn⟩,low ⟨n,hn⟩⟩
    · intro n hn;rw [eqn n hn,val ⟨n,hn⟩];exact top ⟨n,hn⟩
    · rw [eqn nMax.val nMax.property];exact (val nMax).symm
theorem rosterBit (b : Bool) : 0≤bit b ∧ bit b≤1 := by cases b <;> norm_num [bit]
theorem coverage {p} (d : Input p) (x : Plan p) (i : I p) :
    (bit (x.onCall i)≤bit (d.available i) ∧ bit (x.onCall i)≤∑ s,bit (d.eligible i s)) ↔
    bit (x.onCall i)≤∑ s,bit (d.available i)*bit (d.eligible i s) := by
  have nn : 0≤∑ s,bit (d.eligible i s) := by simpa using sumLE Finset.univ (fun _=>0) _ (fun s _=>(rosterBit (d.eligible i s)).1)
  cases h:d.available i <;> cases hx:x.onCall i <;> simp [bit,h,hx] at nn ⊢
theorem regular (b u v : Bool) : (bit b≤bit u ∧ bit b≤bit v) ↔ bit b≤bit u*bit v := by
  cases b <;> cases u <;> cases v <;> norm_num [bit]
def firstStage {p} (d : Input p) (x : Plan p) :=
  (∀ i s,bit (x.regular i s)≤bit (d.available i) ∧ bit (x.regular i s)≤bit (d.eligible i s)) ∧
  (∀ i,bit (x.onCall i)≤bit (d.available i) ∧ bit (x.onCall i)≤∑ s,bit (d.eligible i s)) ∧
  (∀ i j,bit (x.onCall j)≤bit (x.onCall i)+1-bit (d.priority i j)) ∧
  (∀ i,(∑ s,bit (x.regular i s))+bit (x.onCall i)≤1)
theorem firstIff {p} (d : Input p) (x : Plan p) : firstStage d x ↔ (model p).feasible d x := by
  unfold firstStage model
  simp only [coverage,regular,add_comm (∑ _,_)]
theorem choicesCount {p} {A : Type} [Fintype A] (code : A→I p→Option (S p)) (unique : Function.Injective code)
    (count : Fintype.card A=(1+p.hospitals)^p.physicians) : Function.Surjective code := by
  apply ((Fintype.bijective_iff_injective_and_card code).mpr ⟨unique,?_⟩).2
  simp [Fintype.card_pi, count,S,I,Nat.add_comm]
theorem indicators {p} (q : Call p) (lim : ∀ i,(∑ s,bit (q i s))≤1) :
    ∃ selection : I p→Option (S p),∀ i s, q i s=true ↔ selection i=some s := by
  classical
  have uniq (i) (a b : S p) (qa : q i a=true) (qb : q i b=true) : a=b := by
    let set:=Finset.univ.filter (fun s=>q i s=true)
    have count : (set.card:ℝ)= ∑ s,bit (q i s) := by simp [set,bit,Finset.sum_boole]
    have small : set.card≤1 := by
      have bnd : (set.card:ℝ)≤1 := count.trans_le (lim i)
      exact_mod_cast bnd
    exact Finset.card_le_one.mp small a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,qa⟩) b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,qb⟩)
  let f (i : I p) : Option (S p) := if h:∃ s,q i s=true then some (Classical.choose h) else none
  refine ⟨f,?_⟩
  intro i s;by_cases h:∃ s,q i s=true
  · simp only [f,dif_pos h,Option.some.injEq]
    exact ⟨fun e=>uniq i _ _ (Classical.choose_spec h) e,fun e=>e ▸ Classical.choose_spec h⟩
  · simp [f,h,show q i s≠true from fun e=>h ⟨s,e⟩]
theorem aggregatedFees {p} (d : Input p) (x : Plan p) (q : Call p) (s : S p) :
    hours d x q s=d.regularHours*(∑ i,bit (x.regular i s))+d.callHours*(∑ i,bit (q i s)) ∧
    callCost d x q=∑ i,(d.calledFee*(∑ j,bit (q i j))+d.idleCallFee*(bit (x.onCall i)-∑ j,bit (q i j))) := by
  simp [hours,callCost,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
theorem summedCall {p} (x : Plan p) (q : Call p) (i : I p) :
    (∑ s,bit (q i s))≤bit (x.onCall i) ↔ ((∀ s,bit (q i s)≤bit (x.onCall i)) ∧ (∑ s,bit (q i s))≤1) := by
  have one (s : S p) : bit (q i s)≤∑ j,bit (q i j) := by
    have le:=sumLE Finset.univ (fun j=>if j=s then bit (q i s) else 0) (fun j=>bit (q i j))
      (fun j _=>by by_cases e:j=s <;> simp [e,(rosterBit (q i j)).1])
    simpa using le
  constructor
  · intro h;exact ⟨fun s=>(one s).trans h,h.trans (rosterBit _).2⟩
  · rintro ⟨each,lim⟩
    cases h:x.onCall i with
    | true => simpa [bit] using lim
    | false =>
      have z (s) : bit (q i s)=0 := le_antisymm (by simpa [h,bit] using each s) (rosterBit _).1
      simp only [z,Finset.sum_const_zero];rfl
def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Plan p×ℝ
  accepts := (model p).accepts
  feasible := fun d y=>firstStage d y.1 ∧ extrema d y.1 y.2
  observe := fun _ y=>y.1
  value := fun _ y=>y.2
  sense := .min
theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun d x=>(x,(model p).value d x)) (fun _ y=>y.1)
    rfl (fun _=>Iff.rfl)
  · intro d hd x hx
    exact ⟨⟨(firstIff d x).mpr hx,(exactValue d hd x _).mpr rfl⟩,rfl,rfl⟩
  · rintro d hd ⟨x,v⟩ ⟨hx,e⟩;exact ⟨(firstIff d x).mp hx,rfl,((exactValue d hd x _).mp e).symm⟩
#print axioms wholeCertificate
#print axioms tableComplete
#print axioms choicesCount
#print axioms indicators
#print axioms summedCall
#print axioms aggregatedFees
#print axioms optimumCall
#print axioms exactValue
#print axioms worstEq
end
end NativeRecourse
