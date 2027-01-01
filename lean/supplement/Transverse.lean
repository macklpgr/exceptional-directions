import Strips

open MeasureTheory Finset

noncomputable section
namespace Exceptional

variable {a u U t η F C H : ℝ} {ℓ n : ℕ} {μ : Measure Point} [IsProbabilityMeasure μ]

/-- Two narrow projection intervals localize their joint preimage.
U is a uniform upper bound for the reciprocal separation. -/
lemma pair_disk (ha : |a| ≤ 1) (hu : 1 ≤ U) (hsep : 1 ≤ U * |u-a|)
    (q b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z : Point, ∀ p : Point, proj a p ∈ Set.Icc q (q+r) →
      proj u p ∈ Set.Icc b (b+r) → p ∈ disk z (6*U*r) := by
  have up : 0 < U := by linarith
  have ne : u-a ≠ 0 := by
    intro e
    norm_num [e] at hsep
  let x := (b-q)/(u-a)
  let z : Point := (x, q-a*x)
  have hz : proj a z = q := by simp [z, proj]
  have hz' : proj u z = b := by
    change q-a*x+u*x = b
    have e : (u-a)*x = b-q := mul_div_cancel₀ _ ne
    linarith
  refine ⟨z, ?_⟩
  intro p hy hx
  have hid : (u-a)*(p.1-z.1) = proj u p - proj u z - (proj a p - proj a z) := by
    unfold proj
    ring
  have hdiff : |(u-a)*(p.1-z.1)| ≤ r := by
    rw [hid, hz, hz', abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [abs_mul] at hdiff
  have dx : |p.1-z.1| ≤ U*r := by
    calc
      _ ≤ U * |u-a| * |p.1-z.1| := le_mul_of_one_le_left (abs_nonneg _) hsep
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff up.le
  have dy : |p.2-z.2| ≤ 2*(U*r) := by
    have e : p.2-z.2 = proj a p - proj a z - a*(p.1-z.1) := by unfold proj; ring
    rw [e, hz]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₁ : |proj a p - q| ≤ r := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
    have h₂ := mul_le_mul ha dx (abs_nonneg _) zero_le_one
    linarith [le_mul_of_one_le_left hr.le hu]
  change (p.1-z.1)^2 + (p.2-z.2)^2 < (6*U*r)^2
  have sx := sq_le_sq.mpr (dx.trans (le_abs_self _))
  have sy := sq_le_sq.mpr (dy.trans (le_abs_self _))
  nlinarith [show 0 < (U*r)^2 by positivity]

/-- The single-coordinate estimate of Section 4, before substituting
the exponential bound on the number of transverse intervals. -/
theorem single_coordinate (ha : |a| ≤ 1) (hu : 1 ≤ U) (hsep : 1 ≤ U * |u-a|)
    (hf : ∀ (z : Point) (r : ℝ), 0 < r → μ.real (disk z r) ≤ F * r^(t-η))
    {R : Set Point} {j : ℤ} (hr : ∀ p ∈ R, InStrip a (mesh ℓ) j p)
    {V : Finset ℝ} (hv : Covered ℓ u R V) :
    μ.real R ≤ V.card * (F * (6 * U * mesh ℓ)^(t-η)) := by
  have h := pair_disk ha hu hsep (j * mesh ℓ)
  let z := fun b => Classical.choose (h b (mesh_pos ℓ))
  let balls := fun b => disk (z b) (6*U*mesh ℓ)
  have sub : R ⊆ ⋃ b ∈ V, balls b := by
    intro p hp
    obtain ⟨b,hb,hx⟩ := hv p hp
    have hy := (bin_iff (mesh_pos ℓ)).mp (hr p hp).2
    exact Set.mem_iUnion₂.mpr ⟨b,hb,Classical.choose_spec (h b (mesh_pos ℓ)) p
      ⟨hy.1, by linarith [hy.2]⟩ hx⟩
  have up : 0 < U := by linarith
  have mp := mesh_pos ℓ
  calc
    _ ≤ μ.real (⋃ b ∈ V, balls b) := measureReal_mono sub (measure_ne_top μ _)
    _ ≤ ∑ b ∈ V, μ.real (balls b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ V, F * (6 * U * mesh ℓ)^(t-η) :=
      sum_le_sum fun b _ => hf (z b) _ (by positivity)
    _ = _ := by simp


/-- Supply the entire Strips hypothesis of no_dyadic_strips from the
location and retained mass, a Frostman estimate and transverse covers. -/
theorem strips_of_transverse (ha : |a| ≤ 1) (hu : 1 ≤ U) (hsep : 1 ≤ U * |u-a|)
    (hη : 0 ≤ η) (hF : 0 ≤ F) (hC : 0 ≤ C) (hH : C*F*(6*U)^(t-η) ≤ H)
    (hf : ∀ (z : Point) (r : ℝ), 0 < r → μ.real (disk z r) ≤ F * r^(t-η))
    {J : Finset ℤ} {R : ℤ → Set Point}
    (hm : ∀ j ∈ J, MeasurableSet (R j))
    (hr : ∀ j ∈ J, ∀ p ∈ R j, InStrip a (mesh ℓ) j p)
    (htotal : 97 / 100 < ∑ j ∈ J, μ.real (R j))
    (hv : ∀ j ∈ J, ∃ V : Finset ℝ, Covered ℓ u (R j) V ∧
      (V.card : ℝ) ≤ C * growth ℓ (t/2+η)) (n : ℕ) :
    Strips μ a (mesh ℓ) (stripCap t η H ℓ n) J R := by
  have up : 0 < U := by linarith
  have h₀ : 0 ≤ H := le_trans (by positivity) hH
  have hp := growth_pos ℓ (-(t/2))
  have hq := growth_pos (ℓ+n) (2*η)
  have mp := mesh_pos ℓ
  refine ⟨mp, ?_, hm, hr, ?_, htotal⟩
  · unfold stripCap
    positivity
  intro j hj
  obtain ⟨V,hcov,hsize⟩ := hv j hj
  have e : growth ℓ (t/2+η) * mesh ℓ ^ (t-η) =
      growth ℓ (-(t/2)) * growth ℓ (2*η) := by
    have e' : mesh ℓ ^ (t-η) = growth ℓ (-(t-η)) := by rw [growth_eq, neg_neg]
    rw [e', ← growth_add, ← growth_add]
    congr 1
    ring
  have mono : growth ℓ (2*η) ≤ growth (ℓ+n) (2*η) := by
    unfold growth
    rw [pow_add]
    exact le_mul_of_one_le_right (growth_pos _ _).le (growth_one_le n (by linarith))
  calc
    _ ≤ (V.card : ℝ) * (F * (6 * U * mesh ℓ)^(t-η)) :=
      single_coordinate ha hu hsep hf (hr j hj) hcov
    _ ≤ C * growth ℓ (t/2+η) * (F * (6*U*mesh ℓ)^(t-η)) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = C*F*(6*U)^(t-η) * (growth ℓ (t/2+η) * mesh ℓ ^ (t-η)) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 6*U) mp.le]
      ring
    _ = C*F*(6*U)^(t-η) * growth ℓ (-(t/2)) * growth ℓ (2*η) := by rw [e, ← mul_assoc]
    _ ≤ stripCap t η H ℓ n := mul_le_mul (mul_le_mul_of_nonneg_right hH hp.le)
      mono (growth_pos _ _).le (mul_nonneg h₀ hp.le)

#print axioms pair_disk
#print axioms single_coordinate
#print axioms strips_of_transverse

end Exceptional
