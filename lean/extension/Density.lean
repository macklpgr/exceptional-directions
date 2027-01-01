import Retention
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Covering.Vitali

open MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace Exceptional

def Lower (μ : Measure Point) (t : ℝ) : Prop :=
  ∀ A : Set Point, MeasurableSet A → μ A ≠ 0 → ENNReal.ofReal t ≤ dimH A

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def denseBalls (μ : Measure Point) (s : ℝ) (n : ℕ) : Set (Point × ℝ) :=
  {p | 0 < p.2 ∧ p.2 ≤ radius n ∧ (8*p.2)^s < μ.real (ball p.1 p.2)}

def heavy (μ : Measure Point) (s : ℝ) (n : ℕ) : Set Point :=
  ⋃ p ∈ denseBalls μ s n, ball p.1 p.2

lemma heavy_open (μ : Measure Point) (s : ℝ) (n : ℕ) : IsOpen (heavy μ s n) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

variable {μ : Measure Point} [IsProbabilityMeasure μ] {s t : ℝ}

/-- Cover the points lying in arbitrarily small high-density balls.
The dilation constant is included in the density threshold. -/
theorem heavy_dimension (μ : Measure Point) [IsProbabilityMeasure μ] (hs : 0 < s) :
    dimH (⋂ n, heavy μ s n) ≤ ENNReal.ofReal s := by
  choose U sub dis cov using fun n =>
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (denseBalls μ s n) Prod.fst Prod.snd (radius n) (fun _ h => h.2.1) 4 (by norm_num)
  have count (n : ℕ) : Countable (U n) :=
    (dis n).countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun p h => ⟨_,mem_ball_self (sub n h).1⟩)
  let A := fun n (p : U n) => ball p.val.1 (4*p.val.2)
  have diam (n) (p : U n) : ediam (A n p) ≤ ENNReal.ofReal (8*p.val.2) := by
    have hp := (sub n p.property).1
    refine ediam_ball_le.trans ?_
    rw [show 8*p.val.2 = 2*(4*p.val.2) by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have sum (n) : (∑' p : U n, ediam (A n p)^s) ≤ 1 := by
    let B := fun p : U n => ball p.val.1 p.val.2
    have hd : Pairwise (Function.onFun Disjoint B) := fun i j h =>
      dis n i.property j.property (fun e => h (Subtype.ext e))
    calc
      _ ≤ ∑' p : U n, μ (B p) := by
        refine tsum_le_tsum fun p => ?_
        have hp := sub n p.property
        refine (ENNReal.rpow_le_rpow (diam n p) hs.le).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) hp.1.le) hs.le]
        exact (ENNReal.ofReal_le_ofReal hp.2.2.le).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ _))
      _ = μ (⋃ p, B p) := (measure_iUnion hd (fun _ => measurableSet_ball)).symm
      _ ≤ 1 := prob_le_one
  have tr : Tendsto (fun n => ENNReal.ofReal (8*radius n)) atTop (𝓝 0) := by
    simpa only [radius,mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8)
  have h := Measure.hausdorffMeasure_le_liminf_tsum s (⋂ n, heavy μ s n)
    _ tr A (Eventually.of_forall fun n p => (diam n p).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub n p.property).2.1 (by norm_num))))
    (Eventually.of_forall fun n x hx => by
      obtain ⟨p,hp,he⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx n)
      obtain ⟨q,hq,hsub⟩ := cov n p hp
      exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hsub he⟩)
  have he := h.trans (liminf_le_of_le (h := fun b hb => by
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (sum n)))
  exact dimH_le_of_hausdorffMeasure_ne_top (d := s.toNNReal)
    (by rw [Real.coe_toNNReal _ hs.le]; exact (he.trans_lt ENNReal.one_lt_top).ne)

theorem heavy_null (h : Lower μ t) (hs : 0 < s) (hst : s < t) :
    μ (⋂ n, heavy μ s n) = 0 := by
  by_contra ne
  have le := (h _ (MeasurableSet.iInter fun n => (heavy_open μ s n).measurableSet) ne).trans
    (heavy_dimension μ hs)
  exact ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hst)).mpr hst).not_ge le

def RegularPart (μ : Measure Point) (s : ℝ) (B : Set Point) : Prop :=
  ∃ F : ℝ, 0 ≤ F ∧ ∀ z r, 0 < r → μ.real (ball z r ∩ B) ≤ F * r^s

lemma regular_compl (μ : Measure Point) [IsProbabilityMeasure μ] (hs : 0 < s) (n : ℕ) :
    RegularPart μ s (heavy μ s n)ᶜ := by
  have rp : 0 < radius n := by unfold radius; positivity
  refine ⟨max (8^s) ((radius n ^ s)⁻¹),le_max_of_le_left (by positivity),?_⟩
  intro z r hr
  rcases le_total r (radius n) with le|le
  · by_cases h : (8*r)^s < μ.real (ball z r)
    · have e : ball z r ∩ (heavy μ s n)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ hx => hx.2 (Set.mem_iUnion₂.mpr ⟨(z,r),⟨hr,le,h⟩,hx.1⟩)
      rw [e, measureReal_empty]; positivity
    refine (measureReal_mono Set.inter_subset_left (measure_ne_top μ _)).trans
      ((le_of_not_gt h).trans ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hr.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine measureReal_le_one.trans ?_
    calc
      (1:ℝ) = (radius n ^ s)⁻¹ * radius n ^ s := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow rp.le le hs.le)
        (by positivity) (by positivity)

#print axioms heavy_dimension
#print axioms heavy_null
end Exceptional
