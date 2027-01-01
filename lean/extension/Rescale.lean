import Retention

open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Exceptional

variable {μ : Measure Point} [IsProbabilityMeasure μ]
variable {u a U F C t η α ρ : ℝ} {k n ℓ : ℕ} {B R : Set Point}

def quotaX (t η : ℝ) (ℓ n : ℕ) := growth ℓ (t/2) * growth (ℓ+n) (6*η)
def floorY (t η : ℝ) (ℓ n : ℕ) := growth ℓ (-t/2) * growth (ℓ+n) (-3*η)

lemma nearby_endpoint {d b x y : ℝ} (hd : 0 < d) (h : |x-y| ≤ d) (hb : y ∈ Set.Icc b (b+d)) :
    bin d x ∈ Icc (bin d b - 2) (bin d b + 2) := by
  have e := (bin_iff hd).mp (show bin d b = bin d b from rfl)
  have h₁ : bin d b - 2 ≤ bin d x := by
    rw [bin, bin, Int.le_floor, le_div_iff₀ hd]
    push_cast
    unfold bin at e
    linarith [(abs_le.mp h).1,hb.1,e.1]
  have h₂ : bin d x < bin d b + 3 := by
    rw [bin,bin,Int.floor_lt,div_lt_iff₀ hd]
    push_cast
    unfold bin at e
    linarith [(abs_le.mp h).2,hb.2,e.2]
  rw [mem_Icc]; omega

lemma pullback_bounds {j : ℤ} {z p : Point} {r : ℝ}
    (hr : 0 < r) (hk : r ≤ mesh k) (hu : |u-a| ≤ 2)
    (hp : zoom a (mesh ℓ) j p ∈ disk z r) :
    |proj a p - (j * mesh ℓ + z.2 * mesh ℓ)| ≤ mesh (ℓ+k) ∧
    |proj u p - (j * mesh ℓ + z.2 * mesh ℓ + (u-a)*z.1)| ≤ 3*mesh k := by
  obtain ⟨hx,hy⟩ := disk_bounds hr hp
  change |p.1-z.1| < r at hx
  change |(proj a p - j * mesh ℓ)/mesh ℓ-z.2| < r at hy
  have h := mul_le_mul_of_nonneg_right (hy.le.trans hk) (mesh_pos ℓ).le
  rw [← abs_of_pos (mesh_pos ℓ), ← abs_mul, abs_of_pos (mesh_pos ℓ), sub_mul,
    div_mul_cancel₀ _ (mesh_pos ℓ).ne', sub_sub, mul_comm (mesh k), ← mesh_mul] at h
  refine ⟨h,?_⟩
  have d : proj u p - (j * mesh ℓ + z.2 * mesh ℓ + (u-a)*z.1) =
      proj a p - (j * mesh ℓ + z.2 * mesh ℓ) + (u-a)*(p.1-z.1) := by unfold proj; ring
  rw [d]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have m : mesh (ℓ+k) ≤ mesh k := by
    rw [mesh_mul]; exact mul_le_of_le_one_left (mesh_pos k).le (mesh_unit ℓ)
  linarith [mul_le_mul hu (hx.le.trans hk) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

lemma local_mass (ha : |a| ≤ 1) (hu : |u-a| ≤ 2) (hU : 1 ≤ U) (hs : 1 ≤ U * |u-a|)
    (hf : Frost μ F (t-η)) (hF : 0 ≤ F)
    {V : Finset ℝ} (hv : Covered (ℓ+k) u B V)
    (sub : R ⊆ B) (clean : ∀ p ∈ R, p ∉ waste B u k V (quotaX t η ℓ n))
    (j : ℤ) (z : Point) {r : ℝ} (hr : 0 < r) (hk : r ≤ mesh k) :
    μ.real (zoom a (mesh ℓ) j ⁻¹' disk z r ∩ R) ≤
      quotaX t η ℓ n * (F * (48*U)^(t-η)) * growth (ℓ+k) (-t+η) := by
  let E := zoom a (mesh ℓ) j ⁻¹' disk z r ∩ R
  have up : 0 < U := by linarith
  have mp : 0 < quotaX t η ℓ n := mul_pos (growth_pos _ _) (growth_pos _ _)
  have gp := growth_pos (ℓ+k) (-t+η)
  rcases E.eq_empty_or_nonempty with e | ⟨p,hp⟩
  · change μ.real E ≤ _
    rw [e,measureReal_empty]
    positivity
  let W := nearBins (window k) (bin (window k) (proj u p)) V
  have hw : (W.card : ℝ) ≤ quotaX t η ℓ n := clear_window mp.le (sub hp.2) (clean p hp.2)
  have geom (q) (hq : q ∈ E) := pullback_bounds (ℓ := ℓ) (j := j) (z := z) (p := q) hr hk hu hq.1
  have loc : ∀ q ∈ E, proj a q ∈ Set.Icc
      (j * mesh ℓ + z.2 * mesh ℓ - mesh (ℓ+k))
      (j * mesh ℓ + z.2 * mesh ℓ - mesh (ℓ+k) + 8*mesh (ℓ+k)) := by
    intro q hq
    have h := abs_le.mp (geom q hq).1
    constructor <;> linarith [h.1,h.2,mesh_pos (ℓ+k)]
  have cover : Covered (ℓ+k) u E W := by
    intro q hq
    obtain ⟨b,hb,he⟩ := hv q (sub hq.2)
    refine ⟨b,mem_filter.mpr ⟨hb,nearby_endpoint (window_pos k) (y := proj u q) ?_
      ⟨he.1,?_⟩⟩,he⟩
    · have h := abs_le.mp (geom q hq).2
      have g := abs_le.mp (geom p hp).2
      unfold window
      rw [abs_le]
      constructor <;> linarith [h.1,h.2,g.1,g.2,mesh_pos k]
    · have m := mul_le_of_le_one_left (mesh_pos k).le (mesh_unit ℓ)
      rw [← mesh_mul] at m
      unfold window
      linarith [he.2,mesh_pos k]
  exact (rect_mass ha hU hs hf loc cover).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (by positivity)) gp.le)

lemma mass_cancel (hη : 0 < η) (hk : k ≤ n) (t : ℝ) (ℓ : ℕ) :
    quotaX t η ℓ n * growth (ℓ+k) (-t+η) ≤
      floorY t η ℓ n * growth (ℓ+n) (10*η) * growth k (-t) := by
  simp only [quotaX, floorY, growth_exp, Nat.cast_add,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hη.le]

lemma spare (hα : 0 < α) (hρ : 0 < ρ) (hg : 40*η/α < ρ) (P : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, α*((ℓ : ℝ)+n)/2 ≤ n →
      P * growth (ℓ+n) (10*η) ≤ growth n ρ := by
  filter_upwards [eventually_growth (by linarith : 0 < ρ/2) P] with n hn
  intro ℓ hℓ
  have e : growth (ℓ+n) (10*η) ≤ growth n (ρ/2) := by
    rw [growth_exp,growth_exp,Nat.cast_add]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hα).mp hg).le
      (by positivity : 0 ≤ (ℓ:ℝ)+n),mul_le_mul_of_nonneg_left hℓ hρ.le]
  exact (mul_le_mul hn.le e (growth_pos _ _).le (growth_pos _ _).le).trans_eq
    (by rw [← growth_add,add_halves])

theorem rescaled_bound (ha : |a| ≤ 1) (hu : |u-a| ≤ 2) (hU : 1 ≤ U)
    (hs : 1 ≤ U * |u-a|) (hf : Frost μ F (t-η)) (hF : 0 ≤ F)
    (ht : 0 < t) (hη : 0 < η)
    (hsp : F * (48*U)^(t-η) * 2^t * growth (ℓ+n) (10*η) ≤ growth n ρ)
    (sub : R ⊆ B) (hw : floorY t η ℓ n ≤ μ.real R)
    (clean : ∀ k ≤ n, ∃ V : Finset ℝ, Covered (ℓ+k) u B V ∧
      ∀ p ∈ R, p ∉ waste B u k V (quotaX t η ℓ n))
    (j : ℤ) : BallBound (stripMeasure μ R a (mesh ℓ) j) n t ρ := by
  intro z r hr hr'
  obtain ⟨k,hk,hm,h2⟩ := dyadic_round hr hr'
  obtain ⟨V,hv,hclean⟩ := clean k hk
  have rp := (mesh_pos n).trans_le hr
  have up : 0 < U := by linarith
  have wp : 0 < floorY t η ℓ n := mul_pos (growth_pos _ _) (growth_pos _ _)
  have eq : growth k (-t) ≤ 2^t*r^t := by
    rw [growth_eq,neg_neg,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) rp.le]
    exact Real.rpow_le_rpow (mesh_pos _).le h2 ht.le
  rw [measureReal_def,stripMeasure,Measure.map_apply (zoom_measurable _ _ _) (disk_meas _ _),
    smul_apply,smul_eq_mul,Measure.restrict_apply ((zoom_measurable _ _ _) (disk_meas _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (μ.real R)⁻¹ * μ.real _ ≤ _
  rw [← div_eq_inv_mul,div_le_iff₀ (wp.trans_le hw)]
  let P := F * (48*U)^(t-η)
  have pp : 0 ≤ P := by unfold P; positivity
  have gp := growth_pos (ℓ+n) (10*η)
  calc
    _ ≤ quotaX t η ℓ n * P * growth (ℓ+k) (-t+η) :=
      local_mass ha hu hU hs hf hF hv sub hclean j z rp hm
    _ = P * (quotaX t η ℓ n * growth (ℓ+k) (-t+η)) := by ring
    _ ≤ P * (floorY t η ℓ n * growth (ℓ+n) (10*η) * (2^t*r^t)) :=
      mul_le_mul_of_nonneg_left ((mass_cancel hη hk t ℓ).trans
        (mul_le_mul_of_nonneg_left eq (by positivity))) pp
    _ = P * 2^t * growth (ℓ+n) (10*η) * r^t * floorY t η ℓ n := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hsp (by positivity)) hw wp.le
      (mul_nonneg (growth_pos _ _).le (by positivity))

#print axioms rescaled_bound
end Exceptional
