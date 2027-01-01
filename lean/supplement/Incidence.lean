import Grid

open MeasureTheory Finset Filter

noncomputable section
namespace Exceptional

/-- The external incidence estimate at a single scale, in the range
where the Ren–Wang exponent is (t+κ)/2. K is the implicit constant. -/
def RWAt (n : ℕ) (t κ ε ξ K : ℝ) : Prop :=
  ∀ P ⊆ grid n, P.Nonempty → Spread n t ξ P →
    ∀ M : ℕ, 0 < M → ∀ T : Cell → Finset Cell,
      (∀ Q ∈ P, Assignment n κ ξ M Q (T Q)) →
      growth n ((t+κ)/2 - ε) * M ≤ K * (P.biUnion T).card

/-- Only the instance ε = κ/8 is needed. -/
def RenWang (t κ : ℝ) : Prop :=
  ∃ ξ > 0, ∃ K > 0, ∀ᶠ n in atTop, RWAt n t κ (κ/8) ξ K

/-- Uniform cover at a single scale, with no common source set required. -/
def SmallProjections (μ : Measure Point) (n : ℕ) (D : Finset ℝ) (B : ℝ) : Prop :=
  ∀ c ∈ D, ∃ G ⊆ unitSquare, 1 / 3 ≤ μ.real G ∧
    ∃ C : Finset ℝ, (C.card : ℝ) ≤ B ∧ Covered n c G C

variable {n : ℕ} {t κ ρ ξ L K ε B : ℝ} {D : Finset ℝ}
variable {μ : Measure Point} [IsProbabilityMeasure μ]

/-- At fixed scale, the input forces an actual Ren–Wang configuration
with at most 2B times the number of directions in the entire union. -/
theorem configuration (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hn : 0 < n) (hδ : mesh n ≤ 1 / 10)
    (hs : 30 * n * (growth n ρ * 4 ^ t) ≤ growth n ξ)
    (hu : 6 * L * 4 ^ κ ≤ growth n ξ)
    (hb : BallBound μ n t ρ) (hd : Directions n κ L D)
    (hg : SmallProjections μ n D B) :
    ∃ P ⊆ grid n, P.Nonempty ∧ Spread n t ξ P ∧
      ∃ T : Cell → Finset Cell, (∀ Q ∈ P, Assignment n κ ξ (quota D) Q (T Q)) ∧
        ((P.biUnion T).card : ℝ) ≤ D.card * (2 * B) := by
  let R (c : ℝ) (g : Set Point) := g ⊆ unitSquare ∧ 1 / 3 ≤ μ.real g ∧
    ∃ C : Finset ℝ, (C.card : ℝ) ≤ B ∧ Covered n c g C
  let G := fun c => Classical.epsilon (R c)
  have hG (c) (h : c ∈ D) : R c (G c) := Classical.epsilon_spec (hg c h)
  let C := fun c => Classical.epsilon fun A : Finset ℝ =>
    (A.card : ℝ) ≤ B ∧ Covered n c (G c) A
  have hC (c) (h : c ∈ D) : ((C c).card : ℝ) ≤ B ∧ Covered n c (G c) (C c) :=
    Classical.epsilon_spec (hG c h).2.2
  obtain ⟨P,w,hP,hne,hw,hl,hm⟩ := select_squares μ hn hδ hd.nonempty
    (G := G) fun c h => ⟨(hG c h).1, (hG c h).2.1⟩
  let T := fun Q => Classical.epsilon fun A : Finset Cell =>
    A ⊆ catalogue n D C ∧ Assignment n κ ξ (quota D) Q A
  have hT (Q) (h : Q ∈ P) : T Q ⊆ catalogue n D C ∧ Assignment n κ ξ (quota D) Q (T Q) :=
    Classical.epsilon_spec (assign_square hd hL hu (G := G) (C := C)
      (fun c hc => (hC c hc).2) (hP h))
  refine ⟨P, hP.trans (filter_subset _ _), hne, spread_squares μ ht hρ hb hs hw hl hm,
    T, fun Q h => (hT Q h).2, ?_⟩
  have sub : P.biUnion T ⊆ catalogue n D C := by
    intro U hU
    obtain ⟨Q,hQ,h⟩ := mem_biUnion.mp hU
    exact (hT Q hQ).1 h
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (catalogue_bound fun c hc => (hC c hc).1)

/-- A quantitative consequence for any common upper bound B on cover sizes. -/
theorem cover_lower_bound (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hn : 0 < n) (hδ : mesh n ≤ 1 / 10)
    (hs : 30 * n * (growth n ρ * 4 ^ t) ≤ growth n ξ)
    (hu : 6 * L * 4 ^ κ ≤ growth n ξ)
    (rw : RWAt n t κ ε ξ K)
    (hb : BallBound μ n t ρ) (hd : Directions n κ L D)
    (hg : SmallProjections μ n D B) :
    growth n ((t+κ)/2 - ε) ≤ 12 * K * B := by
  obtain ⟨P,hP,hne,hsp,T,hT,hub⟩ := configuration ht hρ hL hn hδ hs hu hb hd hg
  have d : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hd.nonempty)
  have q : (D.card : ℝ) / 6 ≤ quota D := Nat.le_ceil _
  apply le_of_mul_le_mul_right _ (div_pos d (by norm_num : (0 : ℝ) < 6))
  calc
    _ ≤ growth n ((t+κ)/2 - ε) * quota D :=
      mul_le_mul_of_nonneg_left q (growth_pos _ _).le
    _ ≤ K * (P.biUnion T).card := rw P hP hne hsp _ (quota_pos hd.nonempty) T hT
    _ ≤ K * (D.card * (2 * B)) := mul_le_mul_of_nonneg_left hub hK
    _ = _ := by ring


lemma growth_add (n : ℕ) (s u : ℝ) :
    growth n (s + u) = growth n s * growth n u := by
  unfold growth
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]

lemma growth_eq (n : ℕ) (s : ℝ) : growth n s = (mesh n) ^ (-s) := by
  rw [mesh, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
    inv_inv, ← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  rfl

lemma eventually_growth {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∀ᶠ n in atTop, C < growth n s :=
  (tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hs)).eventually (eventually_gt_atTop C)

lemma eventually_linear {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ growth n s := by
  let a := (2 : ℝ) ^ s
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hs
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by positivity : 0 ≤ a⁻¹) (inv_lt_one_of_one_lt₀ ha)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  change C * ((n : ℝ) ^ 1 * (a⁻¹) ^ n) < 1 at hn
  rw [pow_one, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity),
    one_mul] at hn
  exact hn.le

lemma eventually_mesh : ∀ᶠ n in atTop, mesh n ≤ 1 / 10 := by
  filter_upwards [eventually_growth (by norm_num : (0 : ℝ) < 1) 10] with n h
  simp only [growth, Real.rpow_one] at h
  exact one_div_le_one_div_of_le (by norm_num) h.le

lemma eventually_spatial (h : ρ < ξ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 30 * n * (growth n ρ * 4 ^ t) ≤ growth n ξ := by
  filter_upwards [eventually_linear (sub_pos.mpr h) (30 * 4 ^ t)] with n hn
  calc
    _ = (30 * 4 ^ t * n) * growth n ρ := by ring
    _ ≤ growth n (ξ-ρ) * growth n ρ := mul_le_mul_of_nonneg_right hn (growth_pos _ _).le
    _ = _ := by rw [← growth_add, sub_add_cancel]

lemma eventually_gap (hκ : 0 < κ) (t K : ℝ) :
    ∀ᶠ n in atTop, 12 * K * growth n (t/2+κ/8) < growth n ((t+κ)/2-κ/8) := by
  filter_upwards [eventually_growth (by linarith : 0 < κ / 4) (12*K)] with n hn
  rw [show (t+κ)/2-κ/8 = κ/4+(t/2+κ/8) by ring, growth_add n (κ/4)]
  exact mul_lt_mul_of_pos_right hn (growth_pos _ _)

/-- The simultaneous conditions ruled out by the paper's finite lemma. -/
def Obstruction (n : ℕ) (t κ ρ L : ℝ) : Prop :=
  ∃ (μ : Measure Point) (_ : IsProbabilityMeasure μ) (D : Finset ℝ),
    BallBound μ n t ρ ∧ Directions n κ L D ∧ SmallProjections μ n D (growth n (t/2+κ/8))

/-- Lemma 3, conditional on the discrete incidence theorem. The extra upper
bounds on t and κ in the paper enter only in supplying RenWang t κ. -/
theorem finite_incidence (ht : 0 < t) (hκ : 0 < κ) (rw : RenWang t κ) :
    ∃ ρ > 0, ∀ L : ℝ, 1 ≤ L → ∀ᶠ n in atTop, ¬ Obstruction n t κ ρ L := by
  obtain ⟨ξ,hξ,K,hK,hrw⟩ := rw
  refine ⟨ξ/3, by linarith, ?_⟩
  intro L hL
  filter_upwards [eventually_gt_atTop 0, eventually_mesh,
    eventually_spatial (by linarith : ξ/3 < ξ) t,
    eventually_growth hξ (6 * L * 4 ^ κ), eventually_gap hκ t K, hrw]
    with n hn hδ hs hu gap rw
  rintro ⟨μ, hμ, D, hb, hd, hg⟩
  exact gap.not_ge (cover_lower_bound ht.le (by linarith) (by linarith)
    hK.le hn hδ hs hu.le rw hb hd hg)

#print axioms configuration
#print axioms cover_lower_bound
#print axioms growth_eq
#print axioms finite_incidence

end Exceptional
