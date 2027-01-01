import Transverse

open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Exceptional

variable {μ : Measure Point} [IsProbabilityMeasure μ]
variable {u a U F C t η H : ℝ} {k n ℓ : ℕ} {B : Set Point}

def Frost (μ : Measure Point) (F s : ℝ) : Prop :=
  ∀ z r, 0 < r → μ.real (disk z r) ≤ F * r^s

def Thin (a : ℝ) (A : Set Point) (C v : ℝ) : Prop :=
  ∀ m, ∃ V : Finset ℝ, Covered m a A V ∧ (V.card : ℝ) ≤ C * growth m v

structure Witness (μ : Measure Point) (C v a : ℝ) (A : Set Point) : Prop where
  meas : MeasurableSet A
  mass : 99 / 100 < μ.real A
  square : A ⊆ unitSquare
  thin : Thin a A C v

lemma mesh_mul (ℓ n : ℕ) : mesh (ℓ+n) = mesh ℓ * mesh n := by
  simp only [mesh, pow_add, one_div, mul_inv]

lemma mesh_unit (n : ℕ) : mesh n ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

lemma dyadic_round {r : ℝ} (h : mesh n ≤ r) (h' : r ≤ 1) :
    ∃ k ≤ n, r ≤ mesh k ∧ mesh k ≤ 2*r := by
  let S := (range (n+1)).filter (fun k => r ≤ mesh k)
  have hs : S.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, by simpa [mesh] using h'⟩⟩
  let k := S.max' hs
  obtain ⟨hk,hr⟩ := mem_filter.mp (S.max'_mem hs)
  have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  refine ⟨k,le,hr,?_⟩
  rcases le.eq_or_lt with e|lt
  · rw [e]; linarith [mesh_pos n]
  have e : mesh k = 2 * mesh (k+1) := by unfold mesh; rw [pow_succ]; field_simp
  by_contra! hh
  have : k+1 ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by linarith⟩)
  omega

lemma fiber_meas (a δ : ℝ) (hδ : 0 < δ) (j : ℤ) :
    MeasurableSet {p | bin δ (proj a p) = j} := by
  have hm : Measurable (proj a) := measurable_snd.add (measurable_const.mul measurable_fst)
  simp only [bin_iff hδ]
  exact hm measurableSet_Ico

lemma disk_meas (z : Point) (r : ℝ) : MeasurableSet (disk z r) := by
  have hm : Measurable (fun p : Point => (p.1-z.1)^2 + (p.2-z.2)^2) := by fun_prop
  exact measurableSet_lt hm measurable_const

/-- A common rectangular estimate at a fixed level. Either coordinate may
be covered, with the other confined to one interval of width eight meshes. -/
lemma rect_mass (ha : |a| ≤ 1) (hu : 1 ≤ U) (hsep : 1 ≤ U * |u-a|)
    (hf : Frost μ F (t-η)) {q : ℝ}
    (hy : ∀ p ∈ B, proj a p ∈ Set.Icc q (q+8*mesh k))
    {V : Finset ℝ} (hv : Covered k u B V) :
    μ.real B ≤ V.card * (F * (48*U)^(t-η)) * growth k (-t+η) := by
  have mp := mesh_pos k
  have up : 0 < U := by linarith
  have h (b : ℝ) := pair_disk ha hu hsep q b (by positivity : 0 < 8*mesh k)
  let balls := fun b => disk (h b).choose (6*U*(8*mesh k))
  have sub : B ⊆ ⋃ b ∈ V, balls b := by
    intro p hp
    obtain ⟨b,hb,hx⟩ := hv p hp
    exact Set.mem_iUnion₂.mpr ⟨b,hb,(h b).choose_spec p (hy p hp)
      ⟨hx.1,by linarith [hx.2]⟩⟩
  calc
    _ ≤ μ.real (⋃ b ∈ V, balls b) := measureReal_mono sub (measure_ne_top μ _)
    _ ≤ ∑ b ∈ V, μ.real (balls b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ V, F * (6*U*(8*mesh k))^(t-η) :=
      sum_le_sum fun b _ => hf (h b).choose _ (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show 6*U*(8*mesh k) = 48*U*mesh k by ring,
        Real.mul_rpow (by positivity : 0 ≤ 48*U) mp.le, growth_eq, show -(-t+η) = t-η by ring]
      ring

def window (k : ℕ) := 8 * mesh k

lemma window_pos (k : ℕ) : 0 < window k := mul_pos (by norm_num) (mesh_pos _)

def crowded (k : ℕ) (V : Finset ℝ) (M : ℝ) : Finset ℤ :=
  (V.biUnion fun b => Icc (bin (window k) b - 2) (bin (window k) b + 2)).filter
    fun j => M < (nearBins (window k) j V).card

def waste (B : Set Point) (u : ℝ) (k : ℕ) (V : Finset ℝ) (M : ℝ) :=
  ⋃ j ∈ crowded k V M, B ∩ {p | bin (window k) (proj u p) = j}

lemma clear_window {p : Point} {V : Finset ℝ} {M : ℝ} (hm : 0 ≤ M) (hp : p ∈ B)
    (hw : p ∉ waste B u k V M) :
    ((nearBins (window k) (bin (window k) (proj u p)) V).card : ℝ) ≤ M := by
  by_contra! h
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.cast_pos.mp (hm.trans_lt h))
  exact hw (Set.mem_iUnion₂.mpr ⟨_,mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩,h⟩,hp,rfl⟩)

lemma waste_meas (hB : MeasurableSet B) (u : ℝ) (k : ℕ) (V : Finset ℝ) (M : ℝ) :
    MeasurableSet (waste B u k V M) :=
  (crowded k V M).measurableSet_biUnion fun j _ => hB.inter (fiber_meas u _ (window_pos k) j)

lemma waste_mass (hu : |u| ≤ 1) (hU : 1 ≤ U) (hs : 1 ≤ U * |u-a|)
    (hf : Frost μ F (t-η)) (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hy : Thin a B C (t/2+η)) {M : ℝ} (hM : 0 < M) (V : Finset ℝ) :
    μ.real (waste B u k V M) * M ≤
      5 * V.card * (C * (F * (48*U)^(t-η))) * growth k (-t/2+2*η) := by
  let J := crowded k V M
  let R := fun j => B ∩ {p | bin (window k) (proj u p) = j}
  have count : (J.card : ℝ) * M ≤ 5 * V.card := by
    calc
      _ = ∑ _j ∈ J, M := by simp
      _ ≤ ∑ j ∈ J, ((nearBins (window k) j V).card : ℝ) :=
        sum_le_sum fun j hj => (mem_filter.mp hj).2.le
      _ ≤ _ := overlap _ _ _
  obtain ⟨W,hw,hc⟩ := hy k
  have up : 0 < U := by linarith
  have gp := growth_pos k (-t+η)
  let P := C * (F * (48*U)^(t-η))
  have single (j : ℤ) : μ.real (R j) ≤ P * growth k (-t/2+2*η) := by
    have loc : ∀ p ∈ R j, proj u p ∈ Set.Icc (j * window k) (j * window k + 8*mesh k) := by
      intro p hp
      have hh := (bin_iff (window_pos k)).mp hp.2
      exact ⟨hh.1,by unfold window at *; linarith [hh.2]⟩
    rw [abs_sub_comm] at hs
    refine (rect_mass hu hU hs hf loc (V := W) (fun p hp => hw p hp.1)).trans ?_
    calc
      _ ≤ C * growth k (t/2+η) * (F * (48*U)^(t-η)) * growth k (-t+η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) gp.le
      _ = _ := by
        rw [show -t/2+2*η = (t/2+η)+(-t+η) by ring, growth_add k (t/2+η)]
        unfold P
        ring
  have pp : 0 ≤ P := by unfold P; positivity
  calc
    _ ≤ (∑ j ∈ J, μ.real (R j)) * M :=
      mul_le_mul_of_nonneg_right (measureReal_biUnion_finset_le J R) hM.le
    _ ≤ (∑ _j ∈ J, P * growth k (-t/2+2*η)) * M :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => single j) hM.le
    _ = J.card * M * P * growth k (-t/2+2*η) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count pp) (growth_pos _ _).le

end Exceptional
