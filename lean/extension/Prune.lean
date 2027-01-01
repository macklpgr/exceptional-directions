import Rescale

open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Exceptional

variable {μ : Measure Point} [IsProbabilityMeasure μ]
variable {u a U F C t η α ρ : ℝ} {k n ℓ : ℕ} {B : Set Point}

lemma cost_exponent (hη : 0 < η) (hk : k ≤ n) (t : ℝ) (ℓ : ℕ) :
    growth (ℓ+k) (t/2+η) * growth k (-t/2+2*η) * growth n (2*η) ≤ quotaX t η ℓ n := by
  simp only [quotaX, growth_exp, Nat.cast_add, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hη.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) hη.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη.le]

lemma light_exponent (hη : 0 < η) (t : ℝ) (ℓ n : ℕ) :
    growth ℓ (t/2+η) * floorY t η ℓ n * growth n (2*η) ≤ 1 := by
  simp only [floorY, growth_exp, Nat.cast_add, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) hη.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη.le]

def lossFactor (C F U t η : ℝ) := 5*C*(C*(F*(48*U)^(t-η)))

lemma all_clear (hu : |u| ≤ 1) (hU : 1 ≤ U) (hs : 1 ≤ U * |u-a|)
    (hf : Frost μ F (t-η)) (hF : 0 ≤ F) (hC : 0 ≤ C) (hη : 0 < η)
    (hB : MeasurableSet B) (hx : Thin u B C (t/2+η)) (hy : Thin a B C (t/2+η))
    (hn : ((n:ℝ)+1)*lossFactor C F U t η ≤ growth n (2*η)/200) (ℓ : ℕ) :
    ∃ E ⊆ B, MeasurableSet E ∧ μ.real B ≤ μ.real E + 1/200 ∧
      ∀ k ≤ n, ∃ V : Finset ℝ, Covered (ℓ+k) u B V ∧
        ∀ p ∈ E, p ∉ waste B u k V (quotaX t η ℓ n) := by
  choose V hv hsize using hx
  let M := quotaX t η ℓ n
  let W := fun k => waste B u k (V (ℓ+k)) M
  let T := ⋃ k ∈ range (n+1), W k
  have up : 0 < U := by linarith
  have mp : 0 < M := mul_pos (growth_pos _ _) (growth_pos _ _)
  have gp := growth_pos n (2*η)
  have bound (k) (hk : k ∈ range (n+1)) : μ.real (W k) * growth n (2*η) ≤ lossFactor C F U t η := by
    let P := C*(F*(48*U)^(t-η))
    have pp : 0 ≤ P := by unfold P; positivity
    apply le_of_mul_le_mul_right _ mp
    calc
      _ = μ.real (W k) * M * growth n (2*η) := by ring
      _ ≤ 5 * (V (ℓ+k)).card * P * growth k (-t/2+2*η) * growth n (2*η) :=
        mul_le_mul_of_nonneg_right (waste_mass hu hU hs hf hF hC hy mp _) gp.le
      _ ≤ 5 * (C * growth (ℓ+k) (t/2+η)) * P * growth k (-t/2+2*η) * growth n (2*η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsize _) (by norm_num)) pp)
          (growth_pos _ _).le) gp.le
      _ = 5*C*P * (growth (ℓ+k) (t/2+η) * growth k (-t/2+2*η) * growth n (2*η)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (cost_exponent hη (Nat.le_of_lt_succ (mem_range.mp hk)) t ℓ) (by positivity : 0 ≤ 5*C*P)
  have ht : μ.real T ≤ 1/200 := by
    apply le_of_mul_le_mul_right _ gp
    calc
      _ ≤ (∑ k ∈ range (n+1), μ.real (W k)) * growth n (2*η) :=
        mul_le_mul_of_nonneg_right (measureReal_biUnion_finset_le _ _) gp.le
      _ ≤ ∑ _k ∈ range (n+1), lossFactor C F U t η := by rw [sum_mul]; exact sum_le_sum bound
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]; linarith
  have mt : MeasurableSet T := (range (n+1)).measurableSet_biUnion fun _ _ => waste_meas hB _ _ _ _
  refine ⟨B \ T, Set.sdiff_subset, hB.diff mt, ?_, fun k hk => ⟨V _,hv _,?_⟩⟩
  · have hm := measureReal_inter_add_sdiff (μ := μ) (s := B) mt
    have le : μ.real (B ∩ T) ≤ μ.real T := measureReal_mono Set.inter_subset_right (measure_ne_top μ _)
    linarith
  · intro p hp h
    exact hp.2 (Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),h⟩)

lemma thin_sub {E : Set Point} {v : ℝ} (h : Thin a B C v) (he : E ⊆ B) : Thin a E C v := by
  intro k
  obtain ⟨V,hv,hc⟩ := h k
  exact ⟨V,fun p hp => hv p (he hp),hc⟩

lemma heavy_strips (hη : 0 < η) (hC : 0 ≤ C)
    (hB : MeasurableSet B) (hy : Thin a B C (t/2+η)) (hm : 195/200 < μ.real B)
    (hn : 2*C ≤ growth n (2*η)/200) (ℓ : ℕ) :
    ∃ J : Finset ℤ, ∃ R : ℤ → Set Point,
      (∀ j ∈ J, MeasurableSet (R j) ∧ R j ⊆ B ∧
        (∀ p ∈ R j, bin (mesh ℓ) (proj a p) = j) ∧ floorY t η ℓ n ≤ μ.real (R j)) ∧
      97/100 < ∑ j ∈ J, μ.real (R j) := by
  obtain ⟨V,hv,hc⟩ := hy ℓ
  let f := fun b => bin (mesh ℓ) b
  let I := V.image f ∪ V.image (fun b => f b + 1)
  let R := fun j => B ∩ {p | bin (mesh ℓ) (proj a p) = j}
  let J := I.filter (fun j => floorY t η ℓ n ≤ μ.real (R j))
  have ic : (I.card : ℝ) ≤ 2 * (C * growth ℓ (t/2+η)) := by
    have h : I.card ≤ V.card + V.card := card_union_le _ _ |>.trans
      (Nat.add_le_add card_image_le card_image_le)
    have e := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_add] at e
    linarith
  have gp := growth_pos n (2*η)
  have small : (I.card : ℝ) * floorY t η ℓ n ≤ 1/200 := by
    have wp : 0 < floorY t η ℓ n := mul_pos (growth_pos _ _) (growth_pos _ _)
    apply le_of_mul_le_mul_right _ gp
    calc
      _ ≤ 2*(C*growth ℓ (t/2+η)) * floorY t η ℓ n * growth n (2*η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ic wp.le) gp.le
      _ = 2*C*(growth ℓ (t/2+η)*floorY t η ℓ n*growth n (2*η)) := by ring
      _ ≤ 2*C*1 := mul_le_mul_of_nonneg_left (light_exponent hη _ _ _) (by positivity)
      _ ≤ _ := by linarith
  have sub : B ⊆ ⋃ j ∈ I, R j := by
    intro p hp
    obtain ⟨b,hb,h⟩ := hv p hp
    refine Set.mem_iUnion₂.mpr ⟨bin (mesh ℓ) (proj a p),?_,hp,rfl⟩
    rcases two_bins (mesh_pos ℓ) h with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨b,hb,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b,hb,e.symm⟩)
  have mass : μ.real B ≤ ∑ j ∈ I, μ.real (R j) :=
    (measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have cut : (∑ j ∈ I, μ.real (R j)) ≤ I.card * floorY t η ℓ n + ∑ j ∈ J, μ.real (R j) := by
    have wp : 0 < floorY t η ℓ n := mul_pos (growth_pos _ _) (growth_pos _ _)
    unfold J
    rw [sum_filter,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split <;> linarith
  exact ⟨J,R,fun j hj => ⟨hB.inter (fiber_meas _ _ (mesh_pos _) _),Set.inter_subset_left,
    fun _ hp => hp.2,(mem_filter.mp hj).2⟩, by linarith⟩

theorem retained_strips (ht : 0 < t) (hη : 0 < η) (hα : 0 < α)
    (hρ : 0 < ρ) (hg : 40*η/α < ρ) (hF : 0 ≤ F) (hC : 0 ≤ C) (hU : 1 ≤ U)
    (H : ℝ) (hH : C*F*(6*U)^(t-η) ≤ H) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, α*((ℓ : ℝ)+n)/2 ≤ n →
      ∀ (μ : Measure Point) [IsProbabilityMeasure μ] (u a : ℝ) (X Y : Set Point),
      |u| ≤ 1 → |a| ≤ 1 → 1 ≤ U * |u-a| → Frost μ F (t-η) →
      Witness μ C (t/2+η) u X → Witness μ C (t/2+η) a Y →
      ∃ J : Finset ℤ, ∃ R : ℤ → Set Point,
        Strips μ a (mesh ℓ) (stripCap t η H ℓ n) J R ∧
        ∀ j ∈ J, BallBound (stripMeasure μ (R j) a (mesh ℓ) j) n t ρ := by
  have ep : 0 < 2*η := by positivity
  filter_upwards [spare hα hρ hg (F*(48*U)^(t-η)*2^t),
    eventually_growth ep (400*C), eventually_growth ep (400*lossFactor C F U t η),
    eventually_linear ep (400*lossFactor C F U t η)] with n hsp hc hl hn
  intro ℓ hℓ μ _ u a X Y hu ha hs hf hx hy
  have mb : 98/100 < μ.real (X ∩ Y) := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := X) hy.meas
    have e : μ.real (X \ Y) ≤ μ.real Yᶜ :=
      measureReal_mono (fun _ hp => hp.2) (measure_ne_top μ _)
    rw [probReal_compl_eq_one_sub hy.meas] at e
    linarith [hx.mass,hy.mass]
  obtain ⟨E,sub,me,loss,clean⟩ := all_clear (n := n) hu hU hs hf hF hC hη
    (hx.meas.inter hy.meas) (thin_sub hx.thin Set.inter_subset_left)
    (thin_sub hy.thin Set.inter_subset_right) (by linarith) ℓ
  obtain ⟨J,R,hj,hm⟩ := heavy_strips (μ := μ) (n := n) hη hC me
    (thin_sub hy.thin (sub.trans Set.inter_subset_right)) (by linarith) (by linarith) ℓ
  have ss (j) (h : j ∈ J) := (hj j h).2.1.trans sub
  refine ⟨J,R,strips_of_transverse ha hU hs hη.le hF hC hH hf
    (fun j h => (hj j h).1) (fun j h p hp => ⟨hx.square (ss j h hp).1,(hj j h).2.2.1 p hp⟩)
    hm (fun j h => thin_sub hx.thin ((ss j h).trans Set.inter_subset_left) ℓ) n,?_⟩
  intro j h
  refine rescaled_bound ha ((abs_sub _ _).trans (by linarith)) hU hs hf hF ht hη
    (hsp ℓ hℓ) (ss j h) (hj j h).2.2.2 ?_ j
  intro k hk
  obtain ⟨V,hv,hw⟩ := clean k hk
  exact ⟨V,hv,fun p hp => hw p ((hj j h).2.1 hp)⟩

#print axioms retained_strips
end Exceptional
