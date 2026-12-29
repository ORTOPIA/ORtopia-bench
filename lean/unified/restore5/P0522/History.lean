import Necessary
import PlanGraph
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Data.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- An input of the bound repaired-base reference. Its counting paths have
   one jump, NOT the full unit-Poisson law of the manuscript. On the policies
   tested here the running rate equals one up to the terminal instant, and the
   single sale receives the pre-terminal quote. -/
namespace History522
open WholeReference Classical Cardinal MeasurableSpace
open scoped Cardinal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 3600000

abbrev Time := Set.Ioo (0:ℝ) 2
abbrev par : Parameter := ⟨Unit,Time⟩
def count (w : Time) (t : ℝ) : ℝ := if w.val ≤ t then 1 else 0
def sample : Time := ⟨1,by norm_num⟩
def data : Input par where
  horizon := 2
  inventory := 2
  low := 1
  high := 2
  shutoff := some 2
  maxRate := 1
  lowerK := 1
  upperK := 1
  minPeak := 1
  demand := fun _ q => max 0 (2-q)
  poisson := count
  cadlag := fun t g => ∀ r : ℝ, 0 ≤ r → r < t → g r = g 0
  measurable := fun _ _ => True
  integral := fun t f => t * f 0
  stieltjes := fun t g path => g 0 * path t
  almostSure := fun event => event sample
  expect := fun f => f sample
  benchmark := fun _ => 2

def pay (A : Set Time) (w : Time) (t : ℝ) : ℝ :=
  if t = 2 ∧ w ∉ A then 2 else 1
def quote (A : Set Time) : Plan par := ⟨fun _ => pay A⟩

theorem admissible : (model par).accepts data := by
  refine ⟨by norm_num [validShutoff,data], by norm_num [data],by norm_num [data],
    by norm_num [data],by norm_num [data],by norm_num [data],by norm_num [data],by norm_num [data],
    by norm_num [data],⟨(),trivial⟩,⟨sample,trivial⟩,?_,?_,?_,?_,?_,?_⟩
  · intro c q h
    dsimp [data] at *
    rw [max_eq_right (sub_nonneg.mpr h.2)]
    constructor <;> linarith [h.1,h.2]
  · intro c q r h
    dsimp [data] at *
    rw [max_eq_right (sub_nonneg.mpr h.1.2),max_eq_right (sub_nonneg.mpr h.2.1.2)]
    constructor <;> linarith
  · intro c
    exact ⟨1,by norm_num [data]⟩
  · intro c q r b h
    dsimp [data] at *
    rcases h with ⟨⟨hq,hq'⟩,⟨hr,hr'⟩,hb,hb'⟩
    have hhi : b*q+(1-b)*r ≤ 2 := by
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hq'),
        mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hr')]
    refine ⟨b*q+(1-b)*r, ⟨?_,hhi⟩, ?_⟩
    · nlinarith [mul_nonneg hb (sub_nonneg.mpr hq),
        mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hr)]
    · rw [max_eq_right (sub_nonneg.mpr hhi),max_eq_right (sub_nonneg.mpr hq'),
          max_eq_right (sub_nonneg.mpr hr')]
      constructor
      · ring
      · linarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sq_nonneg (q-r))]
  · intro w
    exact if_neg (not_le.mpr (show 0 < (w:Time).val from w.property.1))
  · intro c
    refine ⟨by norm_num [data],?_⟩
    symm
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨fun _ => 1, ?_⟩
      norm_num [data,encodedQuote]
    · rintro _ ⟨f,rfl⟩
      dsimp [data]
      by_cases h : 0 ≤ 2 - f 0
      · rw [max_eq_right h]
        split_ifs <;> nlinarith [sq_nonneg (f 0 - 1)]
      · rw [max_eq_left (le_of_not_ge h)]
        split_ifs <;> norm_num

theorem identify {u w : Time}
    (h : ∀ s : ℝ, 0 ≤ s ∧ s < 2 → count u s = count w s) : u = w := by
  have h1 := h u.val ⟨u.property.1.le,u.property.2⟩
  have h2 := h w.val ⟨w.property.1.le,w.property.2⟩
  apply Subtype.ext
  apply le_antisymm
  · by_contra hn
    norm_num [count,hn] at h2
  · by_contra hn
    norm_num [count,hn] at h1

theorem accepted (A : Set Time) : (model par).feasible data (quote A) := by
  refine ⟨?_,?_,?_⟩
  · intro c w
    constructor
    · intro r _ hr
      change r < (2:ℝ) at hr
      norm_num [quote,pay,ne_of_lt hr]
    · intro t ht
      left
      dsimp [data,quote,pay]
      split <;> norm_num
  · intro c u e w t ht
    by_cases he : t = 2
    · subst t
      have k : u = w := by
        apply identify
        intro s hs
        have hk := ht.2 s hs
        norm_num [data,quote,pay] at hk
        exact hk
      rw [k]
    · simp [quote,pay,he]
  · intro c
    norm_num [data,count,quote,pay,sample]

/- At most continuum many threshold events, even allowing observations at
   arbitrary times; consequently their generated sigma algebra cannot
   distinguish every subset as a measurable event. -/
def gens : Set (Set Time) :=
  Set.range (fun a : ℝ × ℝ => {w | count w a.1 ≤ a.2})

theorem hidden : ∃ A : Set Time, ¬ GenerateMeasurable gens A := by
  have ht : #Time = 𝔠 := mk_Ioo_real (by norm_num : (0:ℝ) < 2)
  have hsize : #gens ≤ 𝔠 := by
    unfold gens
    apply mk_range_le.trans
    simp [mk_prod,mk_real,continuum_mul_self]
  have hlim := cardinal_generateMeasurable_le_continuum hsize
  by_contra h
  have hall : ∀ A : Set Time, GenerateMeasurable gens A :=
    fun A => Classical.byContradiction (fun hn => h ⟨A,hn⟩)
  have he : {A | GenerateMeasurable gens A} = Set.univ := Set.eq_univ_of_forall hall
  rw [he,mk_univ,mk_set,ht] at hlim
  exact (not_le.mpr (cantor _)) hlim

def sigma (E : Unit → Time → Prop) : Prop :=
  GenerateMeasurable gens {w | E () w}

theorem univG : GenerateMeasurable gens Set.univ := by
  simpa using (GenerateMeasurable.compl ∅ (GenerateMeasurable.empty (s:=gens)))

theorem infoNeeded {A : Set Time} (h : necessaryInfo par data (quote A)) :
    GenerateMeasurable gens A := by
  have hi := h 2 (by norm_num [data]) sigma
  have goal : sigma (fun _ w => pay A w 2 ≤ 1) := by
    apply hi _ 1
    refine ⟨univG,?_,?_,?_⟩
    · intro E hE
      exact .compl _ hE
    · intro E hE
      change GenerateMeasurable gens {w | ∃ n, E n () w}
      have he : {w | ∃ n, E n () w} = ⋃ n, {w | E n () w} := by ext; simp
      rw [he]
      exact .iUnion _ hE
    · intro s hs b
      constructor
      · change GenerateMeasurable gens {w | pay A w s ≤ b}
        by_cases hb : 1 ≤ b
        · simpa [pay,ne_of_lt hs.2,hb] using univG
        · simpa [pay,ne_of_lt hs.2,hb] using (GenerateMeasurable.empty (s:=gens))
      · change GenerateMeasurable gens _
        norm_num [data,quote,pay]
        exact .basic _ ⟨(s,b),rfl⟩
  change GenerateMeasurable gens {w | pay A w 2 ≤ 1} at goal
  have he : {w | pay A w 2 ≤ 1} = A := by
    ext w
    by_cases hw : w ∈ A <;> norm_num [pay,hw]
  rwa [he] at goal

theorem cost (A : Set Time) : (model par).value data (quote A) = (1:ℝ) / 2 := by
  change sSup (Set.range (fun _ : Unit => 1 - (pay A sample 0 *
    count sample (2 * (if pay A sample 0 = 0 then 0 else max 0 (2 - pay A sample 0)))) / 2)) = _
  norm_num [pay,sample,count,Set.range_const]

theorem obstruction :
    ∃ (d : Input par) (x : Plan par), (model par).accepts d ∧
      (model par).feasible d x ∧ ¬ necessaryInfo par d x := by
  obtain ⟨A,hA⟩ := hidden
  exact ⟨data,quote A,admissible,accepted A,fun h => hA (infoNeeded h)⟩

end
end History522
#print axioms History522.admissible
#print axioms History522.accepted
#print axioms History522.hidden
#print axioms History522.infoNeeded
#print axioms History522.cost
#print axioms History522.obstruction
