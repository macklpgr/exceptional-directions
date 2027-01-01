import Incidence

open MeasureTheory Finset Filter
open scoped Classical

noncomputable section
namespace Exceptional

/-! Section 5. The level n here is N in the paper. The variable c
already denotes a rescaled direction, so a = a₀ + λc. -/

variable {n : ℕ} {a₀ δ κ L t ρ B W : ℝ} {D : Finset ℝ}
variable {μ : Measure Point} [IsProbabilityMeasure μ]

def zoom (a₀ δ : ℝ) (j : ℤ) (p : Point) : Point :=
  (p.1, (proj a₀ p - j * δ) / δ)

def InStrip (a₀ δ : ℝ) (j : ℤ) (p : Point) : Prop :=
  p ∈ unitSquare ∧ bin δ (proj a₀ p) = j

lemma zoom_measurable (a₀ δ : ℝ) (j : ℤ) : Measurable (zoom a₀ δ j) :=
  measurable_fst.prodMk ((measurable_snd.add
    (measurable_const.mul measurable_fst)).sub measurable_const |>.div_const _)

lemma zoom_identity (hδ : 0 < δ) (a₀ c : ℝ) (j : ℤ) (p : Point) :
    proj c (zoom a₀ δ j p) = (proj (a₀+δ*c) p - j * δ) / δ := by
  simp only [proj, zoom]
  field_simp
  ring

lemma zoom_unit (hδ : 0 < δ) {j : ℤ} {p : Point} (hp : InStrip a₀ δ j p) :
    zoom a₀ δ j p ∈ unitSquare := by
  have h := (bin_iff hδ).mp hp.2
  refine ⟨hp.1.1, div_nonneg (sub_nonneg.mpr h.1) hδ.le, ?_⟩
  exact (div_lt_iff₀ hδ).mpr (by linarith [h.2])

/-- Restrict, normalize, then push forward. -/
def stripMeasure (μ : Measure Point) (R : Set Point) (a₀ δ : ℝ) (j : ℤ) :=
  ((μ R)⁻¹ • μ.restrict R).map (zoom a₀ δ j)

lemma strip_probability {R : Set Point} (hw : 0 < μ.real R) (a₀ δ : ℝ) (j : ℤ) :
    IsProbabilityMeasure (stripMeasure μ R a₀ δ j) := by
  have hne : μ R ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hw
  constructor
  rw [stripMeasure, Measure.map_apply (zoom_measurable _ _ _) MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, ENNReal.inv_mul_cancel hne (measure_ne_top μ _)]

lemma image_mass {R A : Set Point} (hr : MeasurableSet R) (hw : 0 < μ.real R)
    (ha : μ.real R / 3 ≤ μ.real (R ∩ A)) (a₀ δ : ℝ) (j : ℤ) :
    1 / 3 ≤ (stripMeasure μ R a₀ δ j).real (zoom a₀ δ j '' (R ∩ A)) := by
  let _ := strip_probability hw a₀ δ j
  have h := Measure.le_map_apply_image (μ := (μ R)⁻¹ • μ.restrict R)
    (zoom_measurable a₀ δ j).aemeasurable (R ∩ A)
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top (stripMeasure μ R a₀ δ j) _) h)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hr,
    Set.inter_eq_self_of_subset_left Set.inter_subset_left, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change 1 / 3 ≤ (μ.real R)⁻¹ * μ.real (R ∩ A)
  rw [← div_eq_inv_mul, le_div_iff₀ hw]
  linarith

/-- All fine intervals whose left endpoints belong to one of five nearby bins. -/
def nearBins (δ : ℝ) (j : ℤ) (C : Finset ℝ) :=
  C.filter fun b => j ∈ Icc (bin δ b - 2) (bin δ b + 2)

theorem overlap (δ : ℝ) (J : Finset ℤ) (C : Finset ℝ) :
    (∑ j ∈ J, ((nearBins δ j C).card : ℝ)) ≤ 5 * C.card := by
  calc
    _ = ∑ j ∈ J, ∑ b ∈ C,
        if j ∈ Icc (bin δ b - 2) (bin δ b + 2) then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter]
      simp [nearBins]
    _ ≤ ∑ _b ∈ C, (5 : ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have h : (J.filter fun j => j ∈ Icc (bin δ b - 2) (bin δ b + 2)).card ≤ 5 := by
        refine (card_le_card (t := Icc (bin δ b - 2) (bin δ b + 2))
          (fun j hj => (mem_filter.mp hj).2)).trans ?_
        rw [Int.card_Icc]
        omega
      exact_mod_cast h
    _ = _ := by simp [mul_comm]


lemma localize (hδ : 0 < δ) {j : ℤ} {p : Point} {c b : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    (hp : InStrip a₀ δ j p)
    (hb : proj (a₀ + δ*c) p ∈ Set.Icc b (b + δ * mesh n)) :
    j ∈ Icc (bin δ b - 2) (bin δ b + 2) := by
  have hx := hp.1.1
  have hY := (bin_iff hδ).mp hp.2
  have hdiff : proj (a₀ + δ*c) p = proj a₀ p + δ * (c*p.1) := by unfold proj; ring
  have hlo : -1 ≤ c*p.1 := by nlinarith [hx.1, hx.2, hc.1]
  have hhi : c*p.1 ≤ 1 := by nlinarith [hx.1, hx.2, hc.2]
  have hm : mesh n ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have l : ((j : ℝ)-2)*δ ≤ b := by
    linarith [hb.2, hY.1, mul_le_mul_of_nonneg_left hlo hδ.le,
      mul_le_mul_of_nonneg_left hm hδ.le]
  have u : b < ((j : ℝ)+2)*δ := by
    linarith [hb.1, hY.2, mul_le_mul_of_nonneg_left hhi hδ.le]
  have l' : j - 2 ≤ bin δ b := by
    rw [bin, Int.le_floor, le_div_iff₀ hδ]
    push_cast
    exact l
  have u' : bin δ b < j + 2 := by
    rw [bin, Int.floor_lt, div_lt_iff₀ hδ]
    push_cast
    exact u
  rw [mem_Icc]
  omega

def FineCover (n : ℕ) (a₀ δ c : ℝ) (A : Set Point) (C : Finset ℝ) : Prop :=
  ∀ p ∈ A, ∃ b ∈ C, proj (a₀ + δ*c) p ∈ Set.Icc b (b + δ * mesh n)

lemma local_cover (hδ : 0 < δ) {j : ℤ} {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    {R A : Set Point} (hr : ∀ p ∈ R, InStrip a₀ δ j p)
    {C : Finset ℝ} (hf : FineCover n a₀ δ c A C) :
    Covered n c (zoom a₀ δ j '' (R ∩ A))
      ((nearBins δ j C).image fun b => (b-j*δ)/δ) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨b,hb,h⟩ := hf p hp.2
  refine ⟨_, mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,localize hδ hc (hr p hp.1) h⟩,rfl⟩,?_⟩
  rw [zoom_identity hδ]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith [h.1]) hδ.le
  · rw [div_le_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne']
    linarith [h.2]


/-- Double counting with nonnegative costs. A direction is retained if
its cost on the chosen strip is less than the entire strip weight. -/
theorem weighted_choice {J : Finset ℤ} (hd : D.Nonempty)
    (w : ℤ → ℝ) (cost : ℤ → ℝ → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j) (hn : ∀ j ∈ J, ∀ c ∈ D, 0 ≤ cost j c)
    (h : ∀ c ∈ D, (∑ j ∈ J, cost j c) < (∑ j ∈ J, w j) / 2) :
    ∃ j ∈ J, ∃ S ⊆ D, (D.card : ℝ) < 2 * S.card ∧ ∀ c ∈ S, cost j c < w j := by
  have havg : (∑ j ∈ J, ∑ c ∈ D, cost j c) < ∑ j ∈ J, (D.card : ℝ) / 2 * w j := by
    rw [sum_comm, ← mul_sum]
    refine (sum_lt_sum_of_nonempty hd h).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    ring
  obtain ⟨j,hj,hcost⟩ := exists_lt_of_sum_lt havg
  let S := D.filter fun c => cost j c < w j
  have bound : (D.card : ℝ) * w j ≤ (∑ c ∈ D, cost j c) + S.card * w j := by
    calc
      _ = ∑ _c ∈ D, w j := by simp
      _ ≤ ∑ c ∈ D, (cost j c + if cost j c < w j then w j else 0) := by
        refine sum_le_sum fun c hc => ?_
        split <;> linarith [hn j hj c hc]
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  refine ⟨j,hj,S,filter_subset _ _,?_,fun c hc => (mem_filter.mp hc).2⟩
  apply lt_of_mul_lt_mul_right _ (hw j hj)
  linarith

lemma directions_subset (hd : Directions n κ L D) (hL : 0 ≤ L)
    {S : Finset ℝ} (hs : S ⊆ D) (hsize : (D.card : ℝ) < 2 * S.card) :
    Directions n κ (2*L) S := by
  have h : (0 : ℝ) < S.card := by linarith [Nat.cast_nonneg (α := ℝ) D.card]
  refine ⟨card_pos.mp (Nat.cast_pos.mp h), fun c hc => hd.slopes c (hs hc),
    fun c hc b hb => hd.separated c (hs hc) b (hs hb), ?_⟩
  intro a l hl V hv hm
  have hpos := (mesh_pos n).trans_le hl
  calc
    _ ≤ L * l ^ κ * D.card := hd.count a l hl V (hv.trans hs) hm
    _ ≤ L * l ^ κ * (2 * S.card) := mul_le_mul_of_nonneg_left hsize.le (by positivity)
    _ = _ := by ring

/-- Inputs after discarding light strips. W bounds a single strip's weight.
The combined weight and the per-strip cap are separate hypotheses. -/
structure Strips (μ : Measure Point) (a₀ δ W : ℝ) (J : Finset ℤ)
    (R : ℤ → Set Point) : Prop where
  width : 0 < δ
  cap : 0 ≤ W
  measurable : ∀ j ∈ J, MeasurableSet (R j)
  location : ∀ j ∈ J, ∀ p ∈ R j, InStrip a₀ δ j p
  weight : ∀ j ∈ J, μ.real (R j) ≤ W
  total : 97 / 100 < ∑ j ∈ J, μ.real (R j)

variable {J : Finset ℤ} {R : ℤ → Set Point}

lemma loss_bound (hs : Strips μ a₀ δ W J R) {A : Set Point}
    (ha : MeasurableSet A) (hm : 99 / 100 < μ.real A) :
    (∑ j ∈ J, μ.real (R j \ A)) < 1 / 100 := by
  have dis : Set.PairwiseDisjoint (↑J) (fun j => R j \ A) := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun p hp hq =>
      hij ((hs.location i hi p hp.1).2.symm.trans (hs.location j hj p hq.1).2)
  rw [← measureReal_biUnion_finset dis (fun j h => (hs.measurable j h).diff ha)]
  refine (measureReal_mono (s₂ := Aᶜ) ?_ (measure_ne_top μ _)).trans_lt ?_
  · exact Set.iUnion₂_subset fun _ _ _ hp => hp.2
  · rw [probReal_compl_eq_one_sub ha]
    linarith

def cost (μ : Measure Point) (R : ℤ → Set Point) (A : ℝ → Set Point)
    (C : ℝ → Finset ℝ) (δ W B : ℝ) (j : ℤ) (c : ℝ) :=
  2 * B * μ.real (R j \ A c) + W * (nearBins δ j (C c)).card

lemma cost_small (hs : Strips μ a₀ δ W J R) (hB : 0 < B)
    {A : ℝ → Set Point} {C : ℝ → Finset ℝ} {c : ℝ}
    (ha : MeasurableSet (A c)) (hm : 99 / 100 < μ.real (A c))
    (hbudget : 25 * W * (C c).card ≤ B) :
    (∑ j ∈ J, cost μ R A C δ W B j c) < (∑ j ∈ J, B * μ.real (R j)) / 2 := by
  unfold cost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (loss_bound hs ha hm).le hB.le
  have h₂ := mul_le_mul_of_nonneg_left (overlap δ J (C c)) hs.cap
  have h₃ := mul_lt_mul_of_pos_left hs.total hB
  linarith


/-- A common strip for a strict majority of the directions, with the
actual normalized image measure and covers at the rescaled mesh. -/
theorem select_strip (hs : Strips μ a₀ δ W J R) (hd : Directions n κ L D)
    (hL : 0 ≤ L) (hB : 0 < B) (A : ℝ → Set Point) (C : ℝ → Finset ℝ)
    (ha : ∀ c ∈ D, MeasurableSet (A c) ∧ 99 / 100 < μ.real (A c))
    (hf : ∀ c ∈ D, FineCover n a₀ δ c (A c) (C c))
    (hbudget : ∀ c ∈ D, 25 * W * (C c).card ≤ B) :
    ∃ j ∈ J, 0 < μ.real (R j) ∧ ∃ S ⊆ D, (D.card : ℝ) < 2 * S.card ∧
      Directions n κ (2*L) S ∧ SmallProjections (stripMeasure μ (R j) a₀ δ j) n S B := by
  have hw := hs.cap
  have hn : ∀ j ∈ J, ∀ c ∈ D, 0 ≤ cost μ R A C δ W B j c := by
    intro j _ c _
    unfold cost
    positivity
  obtain ⟨j,hj,S,hsub,hsize,good⟩ := weighted_choice hd.nonempty
    (fun j => B * μ.real (R j)) (cost μ R A C δ W B)
    (fun _ _ => by positivity) hn
    (fun c h => cost_small hs hB (ha c h).1 (ha c h).2 (hbudget c h))
  have hd' := directions_subset hd hL hsub hsize
  have hpos : 0 < μ.real (R j) := by
    obtain ⟨c,hc⟩ := hd'.nonempty
    have h := (hn j hj c (hsub hc)).trans_lt (good c hc)
    exact pos_of_mul_pos_right h hB.le
  refine ⟨j,hj,hpos,S,hsub,hsize,hd',?_⟩
  intro c hc
  have cheap := good c hc
  unfold cost at cheap
  have hmiss : 0 ≤ 2 * B * μ.real (R j \ A c) := by positivity
  have hcover : 0 ≤ W * (nearBins δ j (C c)).card := by positivity
  have hm : μ.real (R j) / 3 ≤ μ.real (R j ∩ A c) := by
    have e := measureReal_inter_add_sdiff (μ := μ) (s := R j) (ha c (hsub hc)).1
    have h : 2 * μ.real (R j \ A c) ≤ μ.real (R j) := by
      apply le_of_mul_le_mul_left _ hB
      linarith
    linarith
  have hcount : ((nearBins δ j (C c)).card : ℝ) ≤ B := by
    apply le_of_mul_le_mul_left _ (hpos.trans_le (hs.weight j hj))
    linarith [mul_le_mul_of_nonneg_left (hs.weight j hj) hB.le]
  refine ⟨zoom a₀ δ j '' (R j ∩ A c), ?_,
    image_mass (hs.measurable j hj) hpos hm _ _ _,
    _, ?_, local_cover hs.width (hd'.slopes c hc) (hs.location j hj) (hf c (hsub hc))⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact zoom_unit hs.width (hs.location j hj p hp.1)
  · exact (Nat.cast_le.mpr card_image_le).trans hcount

/-- At sufficiently fine scales the preceding selection contradicts
Lemma 3 if each positive strip has the ball bound from Section 4. -/
theorem no_strips (ht : 0 < t) (hκ : 0 < κ) (rw : RenWang t κ) :
    ∃ ρ > 0, ∀ L : ℝ, 1 ≤ L → ∀ᶠ n in atTop,
      ∀ (μ : Measure Point) [IsProbabilityMeasure μ] (a₀ δ W : ℝ)
        (J : Finset ℤ) (R : ℤ → Set Point) (D : Finset ℝ)
        (A : ℝ → Set Point) (C : ℝ → Finset ℝ),
      Strips μ a₀ δ W J R → Directions n κ L D →
      (∀ j ∈ J, 0 < μ.real (R j) → BallBound (stripMeasure μ (R j) a₀ δ j) n t ρ) →
      (∀ c ∈ D, MeasurableSet (A c) ∧ 99 / 100 < μ.real (A c)) →
      (∀ c ∈ D, FineCover n a₀ δ c (A c) (C c)) →
      (∀ c ∈ D, 25 * W * (C c).card ≤ growth n (t/2+κ/8)) → False := by
  obtain ⟨ρ,hρ,h⟩ := finite_incidence ht hκ rw
  refine ⟨ρ,hρ,?_⟩
  intro L hL
  filter_upwards [h (2*L) (by linarith)] with n hn
  intro μ _ a₀ δ W J R D A C hs hd hb ha hf hbudget
  obtain ⟨j,hj,hpos,S,_,_,hd',hg⟩ := select_strip hs hd (by linarith)
    (growth_pos _ _) A C ha hf hbudget
  exact hn ⟨_,strip_probability hpos a₀ δ j,S,hb j hj hpos,hd',hg⟩

#print axioms overlap
#print axioms weighted_choice
#print axioms strip_probability
#print axioms select_strip
#print axioms no_strips



/-! Restore the original dyadic levels ℓ and ℓ+n. -/

def stripCap (t η H : ℝ) (ℓ n : ℕ) :=
  H * growth ℓ (-(t/2)) * growth (ℓ+n) (2*η)

lemma growth_exp (m : ℕ) (s : ℝ) : growth m s = (2 : ℝ) ^ ((m : ℝ)*s) := by
  rw [mul_comm, Real.rpow_mul_natCast (by norm_num)]
  rfl

/-- Absorb the constants uniformly in the initial strip level ℓ. -/
lemma dyadic_budget {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hκ : 0 < κ)
    (hgap : 40 * η / α < κ / 8) (t H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, α * ((ℓ : ℝ)+n) / 2 ≤ n →
      25 * stripCap t η H ℓ n * (H * growth (ℓ+n) (t/2+η)) ≤ growth n (t/2+κ/8) := by
  filter_upwards [eventually_growth (by linarith : 0 < κ/16) (25*H^2)] with n hn
  intro ℓ hscale
  have hexp : 3*η*((ℓ : ℝ)+n) ≤ (n : ℝ)*(κ/16) := by
    have ha := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hα).mp hgap).le
      (by positivity : 0 ≤ (ℓ : ℝ)+n)
    have hb := mul_le_mul_of_nonneg_left hscale hκ.le
    linarith [mul_nonneg hη.le (by positivity : 0 ≤ (ℓ : ℝ)+n)]
  have he : growth ℓ (-(t/2)) * growth (ℓ+n) (2*η) * growth (ℓ+n) (t/2+η) ≤
      growth n (t/2+κ/16) := by
    simp only [growth_exp, Nat.cast_add, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  calc
    _ = 25*H^2 * (growth ℓ (-(t/2)) * growth (ℓ+n) (2*η) * growth (ℓ+n) (t/2+η)) := by
      unfold stripCap
      ring
    _ ≤ 25*H^2 * growth n (t/2+κ/16) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ growth n (κ/16) * growth n (t/2+κ/16) :=
      mul_le_mul_of_nonneg_right hn.le (growth_pos _ _).le
    _ = _ := by rw [← growth_add]; congr 1; ring

/-- Section 5 with the single-coordinate mass bound, the strip ball
estimate and the original projection cover counts supplied as inputs. -/
theorem no_dyadic_strips (ht : 0 < t) (hκ : 0 < κ) (rw : RenWang t κ) :
    ∃ ρ > 0, ∀ L : ℝ, 1 ≤ L → ∀ α η H : ℝ, 0 < α → 0 < η → 0 ≤ H →
      40 * η / α < κ / 8 → ∀ᶠ n : ℕ in atTop,
      ∀ ℓ : ℕ, α * ((ℓ : ℝ)+n) / 2 ≤ n →
      ∀ (μ : Measure Point) [IsProbabilityMeasure μ] (a₀ : ℝ)
        (J : Finset ℤ) (R : ℤ → Set Point) (D : Finset ℝ)
        (A : ℝ → Set Point) (C : ℝ → Finset ℝ),
      Strips μ a₀ (mesh ℓ) (stripCap t η H ℓ n) J R → Directions n κ L D →
      (∀ j ∈ J, 0 < μ.real (R j) →
        BallBound (stripMeasure μ (R j) a₀ (mesh ℓ) j) n t ρ) →
      (∀ c ∈ D, MeasurableSet (A c) ∧ 99 / 100 < μ.real (A c)) →
      (∀ c ∈ D, Covered (ℓ+n) (a₀ + mesh ℓ*c) (A c) (C c)) →
      (∀ c ∈ D, ((C c).card : ℝ) ≤ H * growth (ℓ+n) (t/2+η)) → False := by
  obtain ⟨ρ,hρ,h⟩ := no_strips ht hκ rw
  refine ⟨ρ,hρ,?_⟩
  intro L hL α η H hα hη _ hgap
  filter_upwards [h L hL, dyadic_budget hα hη hκ hgap t H] with n hn hbudget
  intro ℓ hl μ _ a₀ J R D A C hs hd hb ha hf hc
  refine hn μ a₀ _ _ J R D A C hs hd hb ha ?_ ?_
  · intro c hmem
    have he : mesh ℓ * mesh n = mesh (ℓ+n) := by
      simp only [mesh, pow_add, one_div, mul_inv]
    unfold FineCover
    rw [he]
    exact hf c hmem
  · intro c hmem
    exact (mul_le_mul_of_nonneg_left (hc c hmem)
      (mul_nonneg (by norm_num) hs.cap)).trans (hbudget ℓ hl)

#print axioms no_dyadic_strips

end Exceptional
