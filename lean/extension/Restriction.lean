import Packing
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Exceptional

variable {μ : Measure Point} [IsProbabilityMeasure μ] {B K : Set Point} {g : Point → Point}
variable {s v α F C : ℝ}

abbrev Patch := Finset (countableBasis Point)

def patch (I : Patch) := ⋃ i ∈ I, i.val

lemma patch_open (I : Patch) : IsOpen (patch I) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => (isBasis_countableBasis Point).isOpen i.property

lemma patch_approx (hk : IsCompact K) (hp : μ K ≠ 0) :
    ∃ I : Patch, K ⊆ patch I ∧ 99/100 * μ.real (patch I) < μ.real K := by
  have pos : 0 < μ.real K := ENNReal.toReal_pos hp (measure_ne_top μ _)
  have ep : 0 < μ.real K / 100 := by positivity
  obtain ⟨O,sub,ho,_,loss⟩ := hk.isClosed.measurableSet.exists_isOpen_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr ep).ne'
  have cov : ∀ p : K, ∃ i : countableBasis Point, p.val ∈ i.val ∧ i.val ⊆ O := by
    intro p
    obtain ⟨i,hi,hp,hs⟩ := (isBasis_countableBasis Point).exists_subset_of_mem_open
      (sub p.property) ho
    exact ⟨⟨i,hi⟩,hp,hs⟩
  choose f hf hs using cov
  obtain ⟨J,hj⟩ := hk.elim_finite_subcover (fun p => (f p).val)
    (fun p => (isBasis_countableBasis Point).isOpen (f p).property)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hf _⟩)
  refine ⟨J.image f,?_,?_⟩
  · intro p h
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp (hj h)
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hp⟩
  · have le : patch (J.image f) ⊆ O := by
      refine Set.iUnion₂_subset fun i hi => ?_
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact hs j
    have e := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr loss
    rw [ENNReal.toReal_ofReal ep.le,← measureReal_def] at e
    have h := measureReal_inter_add_sdiff (μ := μ) (s := O) hk.isClosed.measurableSet
    rw [Set.inter_eq_self_of_subset_right sub] at h
    linarith [measureReal_mono (μ := μ) le]

def conditionalMap (μ : Measure Point) (B : Set Point) (g : Point → Point) :=
  ((μ B)⁻¹ • μ.restrict B).map g

lemma conditional_prob (hp : μ B ≠ 0) (hg : Continuous g) :
    IsProbabilityMeasure (conditionalMap μ B g) := by
  constructor
  rw [conditionalMap, Measure.map_apply hg.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, ENNReal.inv_mul_cancel hp (measure_ne_top μ _)]

lemma conditional_real (μ : Measure Point) (B : Set Point) (hg : Continuous g)
    {E : Set Point} (he : MeasurableSet E) :
    (conditionalMap μ B g).real E = μ.real (g ⁻¹' E ∩ B) / μ.real B := by
  rw [measureReal_def,conditionalMap,Measure.map_apply hg.measurable he,
    smul_apply,smul_eq_mul,Measure.restrict_apply (hg.measurable he),
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

def UniformBound (s v α : ℝ) : Prop :=
  ∀ (μ : Measure Point) [IsProbabilityMeasure μ] (C F : ℝ),
    0 ≤ C → 0 ≤ F → Frost μ F s → PackLe (Uniform μ C v) α

def LocalSlopes (μ : Measure Point) (g : Point → Point) (B : Set Point) (v : ℝ) :=
  {a | a ∈ Set.Ico (0:ℝ) 1 ∧ ∃ K ⊆ B, IsCompact K ∧ μ K ≠ 0 ∧
    ∃ C : ℝ, Thin a (g '' K) C v}

theorem local_packing (bound : UniformBound s v α) (μ : Measure Point) [IsProbabilityMeasure μ]
    (hg : Continuous g) (unit : ∀ p ∈ B, g p ∈ unitSquare)
    (hF : 0 ≤ F) (hf : ∀ z r, 0 < r → μ.real (g ⁻¹' disk z r ∩ B) ≤ F * r^s) :
    PackLe (LocalSlopes μ g B v) α := by
  let A := fun i : Patch × ℕ => patch i.1 ∩ B
  let ν := fun i => conditionalMap μ (A i) g
  let D := fun i : Patch × ℕ => {a | μ (A i) ≠ 0 ∧ a ∈ Uniform (ν i) i.2 v}
  apply pack_cover D
  · intro i
    by_cases hp : μ (A i) ≠ 0
    · have prob : IsProbabilityMeasure (ν i) := conditional_prob hp hg
      have pos : 0 < μ.real (A i) := ENNReal.toReal_pos hp (measure_ne_top μ _)
      refine (bound (ν i) i.2 (F / μ.real (A i)) (by positivity) (by positivity) ?_).subset
        (fun _ h => h.2)
      intro z r hr
      unfold ν
      rw [conditional_real μ _ hg (disk_meas _ _),div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((measureReal_mono
        (Set.inter_subset_inter Set.Subset.rfl Set.inter_subset_right) (measure_ne_top μ _)).trans
          (hf z r hr)) pos.le
    · intro w _
      exact ⟨∅,Set.countable_empty,fun _ h => False.elim (hp h.1),by simp⟩
  · rintro a ⟨ha,K,sub,hk,hp,C,hc⟩
    obtain ⟨I,hi,hm⟩ := patch_approx hk hp
    obtain ⟨N,hn⟩ := exists_nat_gt C
    let i : Patch × ℕ := (I,N)
    have ka : K ⊆ A i := fun _ h => ⟨hi h,sub h⟩
    have ne : μ (A i) ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hp).trans_le (measure_mono ka))
    have pos : 0 < μ.real (A i) := ENNReal.toReal_pos ne (measure_ne_top μ _)
    refine ⟨i,ne,ha,g '' K,(hk.image hg).isClosed.measurableSet,?_,?_,?_⟩
    · unfold ν
      rw [conditional_real μ _ hg (hk.image hg).isClosed.measurableSet,lt_div_iff₀ pos]
      have le : μ.real (A i) ≤ μ.real (patch I) := measureReal_mono Set.inter_subset_left
      have le' : μ.real K ≤ μ.real (g ⁻¹' (g '' K) ∩ A i) :=
        measureReal_mono fun p h => ⟨⟨p,h,rfl⟩,ka h⟩
      linarith
    · rintro _ ⟨p,hp,rfl⟩
      exact unit p (sub hp)
    · intro m
      obtain ⟨V,hv,hw⟩ := hc m
      exact ⟨V,hv,hw.trans (mul_le_mul_of_nonneg_right hn.le (growth_pos _ _).le)⟩

#print axioms local_packing
end Exceptional
