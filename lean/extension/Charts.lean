import Density
import Restriction

open MeasureTheory Metric Finset
open scoped Classical ENNReal
noncomputable section
namespace Exceptional

variable {s v α a d F : ℝ} {μ : Measure Point} [IsProbabilityMeasure μ]
variable {A B : Set Point} {E : Set ℝ}

lemma Box.close (h : Box E s) : Box (closure E) s := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  intro m
  obtain ⟨V,hv,hw⟩ := h m
  let U := fun b : ℝ => Set.Icc b (b+mesh m)
  have sub : E ⊆ ⋃ b ∈ (V : Set ℝ), U b := by
    intro x hx
    obtain ⟨b,hb,hh⟩ := hw x hx
    exact Set.mem_iUnion₂.mpr ⟨b,hb,hh⟩
  refine ⟨V,hv,?_⟩
  intro x hx
  obtain ⟨b,hb,hh⟩ := Set.mem_iUnion₂.mp (closure_minimal sub
    (V.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc) hx)
  exact ⟨b,hb,hh⟩

lemma Box.lip {f : ℝ → ℝ} {L : ℝ} (h : Box E s) (hl : 0 ≤ L)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) : Box (f '' E) s := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨j,hj⟩ := (eventually_growth (by norm_num : (0:ℝ) < 1) (2*L)).exists
  simp only [growth,Real.rpow_one] at hj
  have small : 2*L*mesh j ≤ 1 := by
    rw [mesh,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨C * growth j s,mul_nonneg hc (growth_pos _ _).le,?_⟩
  intro m
  obtain ⟨V,hv,hw⟩ := h (j+m)
  refine ⟨V.image (fun b => f b - mesh m/2),?_,?_⟩
  · refine ((Nat.cast_le.mpr card_image_le).trans hv).trans_eq ?_
    rw [growth,pow_add,← mul_assoc]
    rfl
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨b,hb,hh⟩ := hw x hx
    have le : |x-b| ≤ mesh (j+m) := by rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]; linarith [hh.2]
    have e := (hf x b).trans (mul_le_mul_of_nonneg_left le hl)
    rw [mesh_mul,abs_le] at e
    have mp := mul_le_mul_of_nonneg_right small (mesh_pos m).le
    refine ⟨_,mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    constructor <;> linarith [e.1,e.2]

lemma PackLe.lip {f : ℝ → ℝ} {L : ℝ} (h : PackLe E s) (hl : 0 ≤ L)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) : PackLe (f '' E) s := by
  intro v hv
  obtain ⟨T,ht,sub,hb⟩ := h v hv
  refine ⟨Set.image f '' T,ht.image _,?_,?_⟩
  · rw [← Set.image_sUnion]
    exact Set.image_mono sub
  · rintro _ ⟨B,hB,rfl⟩
    exact (hb B hB).lip hl hf

omit [IsProbabilityMeasure μ] in
lemma positive_piece {ι : Type} [Countable ι] (ha : μ A ≠ 0)
    (D : ι → Set Point) (hc : ∀ p ∈ A, ∃ i, p ∈ D i) : ∃ i, μ (A ∩ D i) ≠ 0 := by
  by_contra! he
  apply ha
  refine measure_mono_null ?_ (measure_iUnion_null he)
  intro p hp
  obtain ⟨i,hi⟩ := hc p hp
  exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩

lemma compact_positive (hm : MeasurableSet A) (ha : μ A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ μ K ≠ 0 := by
  obtain ⟨K,sub,hk,lt⟩ := hm.exists_isCompact_lt_add (measure_ne_top μ _) ha
  exact ⟨K,sub,hk,fun h => by rw [h,zero_add] at lt; exact lt.false⟩

lemma proj_cont (a : ℝ) : Continuous (proj a) := by unfold proj; fun_prop

lemma thin_positive (hm : MeasurableSet A) (ha : μ A ≠ 0)
    (h : PackLe (proj a '' A) s) (hv : s < v) :
    ∃ K ⊆ A, IsCompact K ∧ μ K ≠ 0 ∧ ∃ C, Thin a K C v := by
  obtain ⟨T,ht,sub,hb⟩ := h v hv
  have ct : Countable T := ht.to_subtype
  obtain ⟨E,he⟩ := positive_piece ha (fun E : T => proj a ⁻¹' closure E.val) (by
    intro p hp
    obtain ⟨E,hE,hx⟩ := sub ⟨p,hp,rfl⟩
    exact ⟨⟨E,hE⟩,subset_closure hx⟩)
  obtain ⟨K,hK,hk,ne⟩ := compact_positive (hm.inter
    (isClosed_closure.measurableSet.preimage (proj_cont a).measurable)) he
  obtain ⟨C,_,hc⟩ := (hb E.val E.property).close
  refine ⟨K,hK.trans Set.inter_subset_left,hk,ne,C,?_⟩
  intro m
  obtain ⟨V,hv,hw⟩ := hc m
  exact ⟨V,fun p hp => hw _ (hK hp).2,hv⟩

/-- A shear adapted to a unit interval of slopes, followed by a translation. -/
def chart (d : ℝ) (i : Cell) (p : Point) : Point := (p.1-i.1,proj d p-i.2)

lemma chart_cont (d : ℝ) (i : Cell) : Continuous (chart d i) := by
  unfold chart proj
  fun_prop

lemma tiles_cover (d : ℝ) (p : Point) : ∃ i, chart d i p ∈ unitSquare :=
  ⟨(⌊p.1⌋,⌊proj d p⌋),⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    Int.fract_nonneg _,Int.fract_lt_one _⟩

lemma chart_thin {C : ℝ} (h : Thin (d+a) A C v) (i : Cell) :
    Thin a (chart d i '' A) C v := by
  intro m
  obtain ⟨V,hv,hc⟩ := h m
  refine ⟨V.image (fun b => b-i.2-a*i.1),?_,(Nat.cast_le.mpr card_image_le).trans hc⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨b,hb,hh⟩ := hv p hp
  refine ⟨_,mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
  have e : proj a (chart d i p) = proj (d+a) p-i.2-a*i.1 := by
    simp only [chart,proj]
    ring
  rw [e]
  constructor <;> linarith [hh.1,hh.2]

lemma chart_disk (d : ℝ) (i : Cell) (z : Point) {r : ℝ} (hr : 0 < r) :
    chart d i ⁻¹' disk z r ⊆ ball (z.1+i.1,z.2+i.2-d*(z.1+i.1)) ((2+|d|)*r) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := disk_bounds (p := chart d i p) hr hp
  simp only [chart,proj] at h₁ h₂
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  have h : |p.1-(z.1+i.1)| < r := by rw [add_comm z.1,← sub_sub]; exact h₁
  have e : p.2-(z.2+i.2-d*(z.1+i.1)) =
      p.2+d*p.1-i.2-z.2 - d*(p.1-(z.1+i.1)) := by ring
  constructor
  · linarith [mul_nonneg (abs_nonneg d) hr.le]
  · rw [e]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left h.le (abs_nonneg d)]

def tile (B : Set Point) (d : ℝ) (i : Cell) := chart d i ⁻¹' unitSquare ∩ B

lemma tiled_packing (bound : UniformBound s v α) (reg : RegularPart μ s B) (d : ℝ) (i : Cell) :
    PackLe (LocalSlopes μ (chart d i) (tile B d i) v) α := by
  obtain ⟨F,hF,hf⟩ := reg
  refine local_packing bound μ (chart_cont _ _) (fun _ h => h.1)
    (by positivity : 0 ≤ F*(2+|d|)^s) ?_
  intro z r hr
  refine (measureReal_mono (Set.inter_subset_inter (chart_disk d i z hr) Set.inter_subset_right)
    (measure_ne_top μ _)).trans ((hf _ _ (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity : 0 ≤ 2+|d|) hr.le,mul_assoc]

#print axioms tiled_packing
end Exceptional
