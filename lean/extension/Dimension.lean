import Angles

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Exceptional

/-- Countable covers by pieces with a common exponent but separate constants. -/
def coverExponents (S : Set ℝ) : Set ℝ :=
  {v | 0 ≤ v ∧ ∃ T : Set (Set ℝ), T.Countable ∧ S ⊆ ⋃₀ T ∧ ∀ E ∈ T, Box E v}

def packingDim (S : Set ℝ) := sInf (coverExponents S)

variable {S : Set ℝ} {s t α v : ℝ} {μ : Measure Point}

lemma Box.increase (h : Box S s) (hv : s ≤ v) : Box S v := by
  obtain ⟨C,hc,box⟩ := h
  refine ⟨C,hc,?_⟩
  intro m
  obtain ⟨V,hv',cov⟩ := box m
  refine ⟨V,hv'.trans (mul_le_mul_of_nonneg_left ?_ hc),cov⟩
  rw [growth_exp,growth_exp]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hv (by positivity))

lemma exponent_one (S : Set ℝ) : 1 ∈ coverExponents S := by
  let I := fun i : ℤ => Set.Ico (i:ℝ) ((i:ℝ)+1)
  refine ⟨zero_le_one,Set.range I,Set.countable_range _,?_,?_⟩
  · intro x _
    exact ⟨_,⟨⌊x⌋,rfl⟩,Int.floor_le x,Int.lt_floor_add_one x⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨1,zero_le_one,?_⟩
    intro m
    let V := Ico i (i+(2^m:ℕ))
    let f := fun j : ℤ => (i:ℝ) + ((j-i:ℤ):ℝ)*mesh m
    refine ⟨V.image f,?_,?_⟩
    · have e : V.card = 2^m := by
        unfold V
        rw [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast]
      refine (Nat.cast_le.mpr (card_image_le.trans_eq e)).trans_eq ?_
      simp [growth]
    · intro x hx
      have h : x-i ∈ Set.Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
      let j := bin (mesh m) (x-i)
      have hj : j ∈ Ico (0:ℤ) ((2^m:ℕ):ℤ) :=
        (mem_product.mp (grid_covers m (p := (x-i,x-i)) ⟨h,h⟩)).1
      have hj' : i+j ∈ V := by
        rw [mem_Ico] at hj ⊢
        omega
      refine ⟨_,mem_image.mpr ⟨i+j,hj',rfl⟩,?_⟩
      have e := (bin_iff (mesh_pos m)).mp (show bin (mesh m) (x-i) = j from rfl)
      unfold f
      rw [add_sub_cancel_left]
      constructor <;> linarith [e.1,e.2]

lemma packingDim_nonneg (S : Set ℝ) : 0 ≤ packingDim S :=
  le_csInf ⟨1,exponent_one S⟩ fun _ h => h.1

lemma packingDim_le (hs : 0 ≤ s) : packingDim S ≤ s ↔ PackLe S s := by
  have lower : BddBelow (coverExponents S) := ⟨0,fun _ h => h.1⟩
  constructor
  · intro h v hv
    obtain ⟨w,hw,lt⟩ := exists_lt_of_csInf_lt (s := coverExponents S) ⟨1,exponent_one S⟩
      (h.trans_lt hv)
    obtain ⟨T,ht,sub,box⟩ := hw.2
    exact ⟨T,ht,sub,fun E he => (box E he).increase lt.le⟩
  · intro h
    by_contra! lt
    obtain ⟨v,hv,hh⟩ := exists_between lt
    exact hh.not_ge (csInf_le lower (show v ∈ coverExponents S from ⟨hs.trans hv.le,h v hv⟩))

lemma packingDim_zero (h : PackLe S 0) : packingDim S = 0 :=
  le_antisymm ((packingDim_le le_rfl).mpr h) (packingDim_nonneg S)

/-- All Borel test sets of positive mass are allowed. -/
def projectedValues (μ : Measure Point) (θ : ℝ) : Set ℝ :=
  {v | ∃ A : Set Point, MeasurableSet A ∧ μ A ≠ 0 ∧ packingDim (orth θ '' A) = v}

def dmu (μ : Measure Point) (θ : ℝ) := sInf (projectedValues μ θ)

def lowerDim (μ : Measure Point) :=
  ⨅ (A : Set Point) (_ : MeasurableSet A) (_ : μ A ≠ 0), dimH A

lemma lowerDim_iff : ENNReal.ofReal t ≤ lowerDim μ ↔ Lower μ t := by
  simp only [lowerDim,le_iInf_iff,Lower]

lemma emeasure_eq [IsProbabilityMeasure μ] (hs : 0 ≤ s) :
    Emeasure μ s = {θ ∈ angles | dmu μ θ ≤ s} := by
  ext θ
  have ne : (projectedValues μ θ).Nonempty :=
    ⟨_,Set.univ,MeasurableSet.univ,by simp,rfl⟩
  have lower : BddBelow (projectedValues μ θ) := by
    refine ⟨0,?_⟩
    rintro _ ⟨A,_,_,rfl⟩
    exact packingDim_nonneg _
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra! lt
    obtain ⟨v,hv,hh⟩ := exists_between lt
    obtain ⟨A,hm,hp,ha⟩ := h v hv
    exact hh.not_ge ((csInf_le lower (show packingDim (orth θ '' A) ∈ projectedValues μ θ from
      ⟨A,hm,hp,rfl⟩)).trans ((packingDim_le (hs.trans hv.le)).mpr ha))
  · intro h v hv
    obtain ⟨w,⟨A,hm,hp,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne
      (show dmu μ θ < v from lt_of_le_of_lt h hv)
    exact ⟨A,hm,hp,(packingDim_le (hs.trans hv.le)).mp lt.le⟩

lemma eset_eq (K : Set Point) (hs : 0 ≤ s) :
    Eset K s = {θ ∈ angles | packingDim (orth θ '' K) ≤ s} := by
  ext θ
  exact and_congr_right fun _ => (packingDim_le hs).symm

/-- Theorem 2 in numerical dimensions. -/
theorem theoremMeasures (ht : 0 < t) (ht' : t < 2) (hα : 0 < α) (hα' : α < 1)
    (rw : IncidenceRange t) :
    ∃ b > 0, ∀ (μ : Measure Point) [IsProbabilityMeasure μ], ENNReal.ofReal t ≤ lowerDim μ →
      packingDim {θ ∈ angles | dmu μ θ ≤ t/2+b} ≤ α ∧
      packingDim {θ ∈ angles | dmu μ θ ≤ t/2} = 0 := by
  obtain ⟨b,hb,h⟩ := measure_theorem ht ht' hα hα' rw
  refine ⟨b,hb,?_⟩
  intro μ _ hl
  obtain ⟨hu,he⟩ := h μ (lowerDim_iff.mp hl)
  rw [← emeasure_eq (by positivity : 0 ≤ t/2+b),← emeasure_eq (by positivity : 0 ≤ t/2)]
  exact ⟨(packingDim_le hα.le).mpr hu,packingDim_zero he⟩

/-- Theorem 1 with the analytic Frostman principle as a separate external input. -/
theorem theoremSets (ht : 0 < t) (ht' : t < 2) (hα : 0 < α) (hα' : α < 1)
    (rw : IncidenceRange t) (af : AnalyticFrostman) :
    ∃ b > 0, ∀ K : Set Point, AnalyticSet K → ENNReal.ofReal t ≤ dimH K →
      packingDim {θ ∈ angles | packingDim (orth θ '' K) ≤ t/2+b} ≤ α ∧
      packingDim {θ ∈ angles | packingDim (orth θ '' K) ≤ t/2} = 0 := by
  obtain ⟨b,hb,h⟩ := set_theorem ht ht' hα hα' rw af
  refine ⟨b,hb,?_⟩
  intro K ha hk
  obtain ⟨hu,he⟩ := h K ha hk
  rw [← eset_eq K (by positivity : 0 ≤ t/2+b),← eset_eq K (by positivity : 0 ≤ t/2)]
  exact ⟨(packingDim_le hα.le).mpr hu,packingDim_zero he⟩

#print axioms packingDim_le
#print axioms theoremMeasures
#print axioms theoremSets
end Exceptional
