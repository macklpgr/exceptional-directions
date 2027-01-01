import Dimension

open MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
namespace Exceptional

lemma source_dim (K : Set Point) (h : volume (Prod.fst '' K) ≠ 0) : ENNReal.ofReal 1 ≤ dimH K := by
  have lip : LipschitzWith 1 (Prod.fst : Point → ℝ) := LipschitzWith.of_dist_le_mul fun x y => by
    simp [Prod.dist_eq]
  have ne : Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ) (Prod.fst '' K) ≠ 0 := by
    simpa using h
  simpa using (le_dimH_of_hausdorffMeasure_ne_zero (d := 1) ne).trans (lip.dimH_image_le K)

/-- The closed set of admissible translations, with no choice of a translation function. -/
theorem translates (rw : IncidenceRange 1) (af : AnalyticFrostman)
    (B T : Set ℝ) (hb : IsClosed B) (hd : packingDim B ≤ 1/2)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ y : ℝ, ∀ a ∈ T, y + a*x ∈ B) :
    packingDim T = 0 := by
  let K := ⋂ a ∈ T, proj a ⁻¹' B
  have closed : IsClosed K := isClosed_iInter fun a => isClosed_iInter fun _ =>
    hb.preimage (proj_cont a)
  have sub : Set.Icc (0:ℝ) 1 ⊆ Prod.fst '' K := by
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨(x,y),Set.mem_iInter₂.mpr hy,rfl⟩
  have pos : volume (Prod.fst '' K) ≠ 0 := by
    intro e
    have := measure_mono_null sub e
    norm_num [Real.volume_Icc] at this
  have f := frost_of_analytic af closed.measurableSet.analyticSet (source_dim K pos)
  refine packingDim_zero ((set_endpoint (by norm_num) (by norm_num) rw f).subset ?_)
  intro a ha
  refine ((packingDim_le (by norm_num : (0:ℝ) ≤ 1/2)).mp hd).subset ?_
  rintro _ ⟨p,hp,rfl⟩
  exact Set.mem_iInter₂.mp hp a ha

#print axioms translates
end Exceptional
