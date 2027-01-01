import Charts

open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Exceptional

def Decomposes (μ : Measure Point) (s : ℝ) : Prop :=
  ∃ B : ℕ → Set Point, (∀ n, MeasurableSet (B n) ∧ RegularPart μ s (B n)) ∧
    μ (⋃ n, B n)ᶜ = 0

variable {μ : Measure Point} [IsProbabilityMeasure μ] {A : Set Point}
variable {t s α κ v b : ℝ}

lemma Lower.decomposes (h : Lower μ t) (hs : 0 < s) (hst : s < t) : Decomposes μ s := by
  refine ⟨fun n => (heavy μ s n)ᶜ,fun n =>
    ⟨(heavy_open _ _ _).measurableSet.compl, regular_compl μ hs n⟩,?_⟩
  simpa only [Set.compl_iUnion,compl_compl] using heavy_null h hs hst

omit [IsProbabilityMeasure μ] in
lemma positive_part (ha : μ A ≠ 0) {B : ℕ → Set Point} (hb : μ (⋃ n, B n)ᶜ = 0) :
    ∃ n, μ (A ∩ B n) ≠ 0 := by
  by_contra! hn
  apply ha
  have sub : A ⊆ (⋃ n, A ∩ B n) ∪ (⋃ n, B n)ᶜ := by
    intro x hx
    by_cases e : x ∈ ⋃ n, B n
    · obtain ⟨n,he⟩ := Set.mem_iUnion.mp e
      exact Or.inl (Set.mem_iUnion.mpr ⟨n,hx,he⟩)
    · exact Or.inr e
  exact measure_mono_null sub (measure_union_null (measure_iUnion_null hn) hb)

/-- Infimum over positive Borel witnesses, expressed by strict tests above the threshold. -/
def ExceptionalMeasure (μ : Measure Point) (s : ℝ) : Set ℝ :=
  {a | ∀ w > s, ∃ A : Set Point, MeasurableSet A ∧ μ A ≠ 0 ∧ PackLe (proj a '' A) w}

def ExceptionalSet (K : Set Point) (s : ℝ) : Set ℝ :=
  {a | PackLe (proj a '' K) s}

lemma decomp_packing (bound : UniformBound s v α) (reg : Decomposes μ s) (hb : b < v) :
    PackLe (ExceptionalMeasure μ b) α := by
  obtain ⟨B,hB,cover⟩ := reg
  let L := fun i : ℤ × ℕ × Cell =>
    (fun x : ℝ => (i.1:ℝ)+x) ''
      LocalSlopes μ (chart i.1 i.2.2) (tile (B i.2.1) i.1 i.2.2) v
  apply pack_cover L
  · intro i
    refine (tiled_packing bound (hB i.2.1).2 i.1 i.2.2).lip zero_le_one ?_
    intro x y
    simp
  intro a ha
  obtain ⟨w,hbw,hw⟩ := exists_between hb
  obtain ⟨A,hm,hp,hproj⟩ := ha w hbw
  obtain ⟨n,hn⟩ := positive_part hp cover
  let d : ℤ := ⌊a⌋
  let c := a-(d:ℝ)
  have eq : (d:ℝ)+c = a := by unfold c; ring
  obtain ⟨i,hi⟩ := positive_piece hn (fun i => chart d i ⁻¹' unitSquare)
    (fun p _ => tiles_cover d p)
  have he : (A ∩ B n) ∩ chart d i ⁻¹' unitSquare = A ∩ tile (B n) d i := by
    rw [Set.inter_assoc,Set.inter_comm (B n)]; rfl
  rw [he] at hi
  have mt : MeasurableSet (tile (B n) d i) :=
    ((measurableSet_Ico.prod measurableSet_Ico).preimage (chart_cont d i).measurable).inter (hB n).1
  obtain ⟨K,sub,hk,ne,C,thin⟩ := thin_positive (hm.inter mt) hi
    (hproj.subset (Set.image_mono Set.inter_subset_left)) hw
  rw [← eq] at thin
  exact ⟨(d,n,i),c,⟨⟨Int.fract_nonneg a,Int.fract_lt_one a⟩,K,sub.trans Set.inter_subset_right,
    hk,ne,C,chart_thin thin i⟩,eq⟩

/-- A probability charging the set in outer measure, with a global power bound.
Different exponents may use different probabilities. -/
def FrostSource (K : Set Point) (t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < t → ∃ μ : Measure Point, IsProbabilityMeasure μ ∧
    μ K ≠ 0 ∧ RegularPart μ s Set.univ

omit [IsProbabilityMeasure μ] in
lemma set_to_measure (h : μ A ≠ 0) : ExceptionalSet A s ⊆ ExceptionalMeasure μ s := by
  intro a ha w hw
  obtain ⟨T,ht,sub,hb⟩ := ha w hw
  have ct : Countable T := ht.to_subtype
  obtain ⟨E,he⟩ := positive_piece h (fun E : T => proj a ⁻¹' closure E.val) (by
    intro p hp
    obtain ⟨E,hE,hx⟩ := sub ⟨p,hp,rfl⟩
    exact ⟨⟨E,hE⟩,subset_closure hx⟩)
  refine ⟨proj a ⁻¹' closure E.val,isClosed_closure.measurableSet.preimage
    (proj_cont a).measurable,fun e => he (measure_mono_null Set.inter_subset_right e),?_⟩
  intro v hv
  refine ⟨{closure E.val},Set.countable_singleton _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,Set.mem_singleton _,hp⟩
  · intro F hf
    rw [Set.mem_singleton_iff.mp hf]
    obtain ⟨C,hc,box⟩ := (hb E.val E.property).close
    refine ⟨C,hc,?_⟩
    intro m
    obtain ⟨V,hv',cov⟩ := box m
    refine ⟨V,hv'.trans (mul_le_mul_of_nonneg_left ?_ hc),cov⟩
    rw [growth_exp,growth_exp]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hv.le (by positivity))

/-- One margin works for all lower-dimensional measures and all Frostman sources. -/
theorem projection_bounds (ht : 0 < t) (hα : 0 < α) (hκ : 0 < κ) (hκα : κ ≤ α/2)
    (rw : RenWang t κ) :
    ∃ b > 0, (∀ (μ : Measure Point) [IsProbabilityMeasure μ], Lower μ t →
        PackLe (ExceptionalMeasure μ (t/2+b)) α) ∧
      ∀ K : Set Point, FrostSource K t → PackLe (ExceptionalSet K (t/2+b)) α := by
  obtain ⟨η,hη,hlt,main⟩ := uniform_packing ht hα hκ hκα rw
  have bound : UniformBound (t-η) (t/2+η) α := main
  have hs := sub_pos.mpr hlt
  have hst : t-η < t := by linarith
  have gap : t/2+η/2 < t/2+η := by linarith
  refine ⟨η/2,by positivity,fun μ _ h => decomp_packing bound (h.decomposes hs hst) gap,?_⟩
  intro K h
  obtain ⟨ν,prob,ne,reg⟩ := h _ hs hst
  have dec : Decomposes ν (t-η) :=
    ⟨fun _ => Set.univ,fun _ => ⟨MeasurableSet.univ,reg⟩,by rw [Set.iUnion_const,Set.compl_univ,measure_empty]⟩
  exact (decomp_packing bound dec gap).subset (set_to_measure ne)

def IncidenceRange (t : ℝ) :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → κ < t → κ < 2-t → RenWang t κ

theorem uniform_theorems (ht : 0 < t) (ht' : t < 2) (hα : 0 < α) (hα' : α < 1)
    (rw : IncidenceRange t) :
    ∃ b > 0, (∀ (μ : Measure Point) [IsProbabilityMeasure μ], Lower μ t →
        PackLe (ExceptionalMeasure μ (t/2+b)) α) ∧
      ∀ K : Set Point, FrostSource K t → PackLe (ExceptionalSet K (t/2+b)) α := by
  let κ := min α (min t (2-t)) / 4
  have kp : 0 < κ := div_pos (lt_min hα (lt_min ht (by linarith))) (by norm_num)
  have le : κ*4 ≤ α := by unfold κ; linarith [min_le_left α (min t (2-t))]
  have le' : κ*4 ≤ min t (2-t) := by unfold κ; linarith [min_le_right α (min t (2-t))]
  exact projection_bounds ht hα kp (by linarith) (rw _ kp (by linarith)
    (by linarith [le'.trans (min_le_left _ _)]) (by linarith [le'.trans (min_le_right _ _)]))

theorem measure_endpoint (ht : 0 < t) (ht' : t < 2) (rw : IncidenceRange t)
    (h : Lower μ t) : PackLe (ExceptionalMeasure μ (t/2)) 0 := by
  intro v hv
  obtain ⟨α,hα,hv'⟩ := exists_between (lt_min hv zero_lt_one)
  obtain ⟨b,hb,meas,_⟩ := uniform_theorems ht ht' hα (lt_min_iff.mp hv').2 rw
  have sub : ExceptionalMeasure μ (t/2) ⊆ ExceptionalMeasure μ (t/2+b) :=
    fun _ he w hw => he w (by linarith)
  exact ((meas μ h).subset sub) v (lt_min_iff.mp hv').1

theorem set_endpoint (ht : 0 < t) (ht' : t < 2) (rw : IncidenceRange t)
    (h : FrostSource A t) : PackLe (ExceptionalSet A (t/2)) 0 := by
  intro v hv
  obtain ⟨α,hα,hv'⟩ := exists_between (lt_min hv zero_lt_one)
  obtain ⟨b,hb,_,sets⟩ := uniform_theorems ht ht' hα (lt_min_iff.mp hv').2 rw
  have sub : ExceptionalSet A (t/2) ⊆ ExceptionalSet A (t/2+b) :=
    fun _ he w hw => he w (by linarith)
  exact ((sets A h).subset sub) v (lt_min_iff.mp hv').1

#print axioms projection_bounds
#print axioms uniform_theorems
#print axioms measure_endpoint
#print axioms set_endpoint
end Exceptional
