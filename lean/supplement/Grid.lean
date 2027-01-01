import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Finset Filter
open scoped BigOperators

noncomputable section
namespace Exceptional

abbrev Point := ℝ × ℝ
abbrev Cell := ℤ × ℤ

/-- Mesh size and the factor δ^(-s) at level n. -/
def mesh (n : ℕ) : ℝ := 1 / 2 ^ n
def growth (n : ℕ) (s : ℝ) : ℝ := ((2 : ℝ) ^ s) ^ n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem growth_pos (n : ℕ) (s : ℝ) : 0 < growth n s := by unfold growth; positivity

def unitSquare : Set Point := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

/-- Open Euclidean balls, in coordinates. -/
def disk (z : Point) (r : ℝ) : Set Point :=
  {p | (p.1 - z.1)^2 + (p.2 - z.2)^2 < r^2}

def bin (δ x : ℝ) : ℤ := ⌊x / δ⌋
def index (δ : ℝ) (p : Point) : Cell := (bin δ p.1, bin δ p.2)
def square (δ : ℝ) (Q : Cell) : Set Point := {p | index δ p = Q}

def grid (n : ℕ) : Finset Cell :=
  let axis := Ico (0 : ℤ) ((2 ^ n : ℕ) : ℤ)
  axis ×ˢ axis

lemma bin_iff {δ x : ℝ} {i : ℤ} (h : 0 < δ) :
    bin δ x = i ↔ (i : ℝ) * δ ≤ x ∧ x < (i + 1 : ℝ) * δ := by
  rw [bin, Int.floor_eq_iff, le_div_iff₀ h, div_lt_iff₀ h]

lemma square_measurable {δ : ℝ} (h : 0 < δ) (Q : Cell) :
    MeasurableSet (square δ Q) := by
  have e : square δ Q =
      Set.Ico ((Q.1 : ℝ) * δ) ((Q.1 + 1 : ℝ) * δ) ×ˢ
      Set.Ico ((Q.2 : ℝ) * δ) ((Q.2 + 1 : ℝ) * δ) := by
    ext p
    simp [square, index, Prod.ext_iff, bin_iff h]
  rw [e]
  exact measurableSet_Ico.prod measurableSet_Ico

lemma grid_covers (n : ℕ) {p : Point} (hp : p ∈ unitSquare) :
    index (mesh n) p ∈ grid n := by
  have axis (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      bin (mesh n) x ∈ Ico (0 : ℤ) ((2 ^ n : ℕ) : ℤ) := by
    rw [mem_Ico, bin, Int.le_floor, Int.floor_lt]
    push_cast
    rw [mesh, one_div, div_inv_eq_mul]
    exact ⟨mul_nonneg hx.1 (by positivity), mul_lt_of_lt_one_left (by positivity) hx.2⟩
  exact mem_product.mpr ⟨axis _ hp.1, axis _ hp.2⟩

lemma grid_card (n : ℕ) : ((grid n).card : ℝ) = (2 ^ n : ℝ) ^ 2 := by
  unfold grid
  rw [card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
  push_cast
  rw [sq]

lemma bin_close {δ x y : ℝ} (h : 0 < δ) (e : bin δ x = bin δ y) :
    |x - y| < δ := by
  obtain ⟨a,b⟩ := (bin_iff h).mp e
  obtain ⟨c,d⟩ := (bin_iff h).mp (show bin δ y = bin δ y from rfl)
  rw [abs_lt]
  constructor <;> linarith

lemma disk_bounds {z p : Point} {r : ℝ} (hr : 0 < r) (hp : p ∈ disk z r) :
    |p.1 - z.1| < r ∧ |p.2 - z.2| < r := by
  change (p.1 - z.1)^2 + (p.2 - z.2)^2 < r^2 at hp
  constructor
  · apply abs_lt.mpr
    exact abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (p.2 - z.2)]) hr.le
  · apply abs_lt.mpr
    exact abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (p.1 - z.1)]) hr.le

def Hits (δ : ℝ) (Q : Cell) (z : Point) (r : ℝ) : Prop :=
  ∃ p ∈ square δ Q, p ∈ disk z r

lemma near_center {δ x y z r : ℝ} (h : 0 < δ) (hr : δ ≤ r)
    (e : bin δ x = bin δ y) (hy : |y - z| < r) : |x - z| < 2 * r := by
  have a := abs_lt.mp (bin_close h e)
  rw [abs_lt] at hy ⊢
  constructor <;> linarith

lemma enlarge {δ r : ℝ} {z : Point} {Q : Cell} (h : 0 < δ) (hr : δ ≤ r)
    (hit : Hits δ Q z r) : square δ Q ⊆ disk z (4 * r) := by
  rintro p hp
  obtain ⟨q,hq,hb⟩ := hit
  have e : index δ p = index δ q := Eq.trans hp (Eq.symm hq)
  obtain ⟨a,b⟩ := disk_bounds (h.trans_le hr) hb
  have u := near_center h hr (congrArg Prod.fst e) a
  have v := near_center h hr (congrArg Prod.snd e) b
  change (p.1 - z.1)^2 + (p.2 - z.2)^2 < (4 * r)^2
  nlinarith [sq_lt_sq.mpr (u.trans_le (le_abs_self _)),
    sq_lt_sq.mpr (v.trans_le (le_abs_self _))]

variable (μ : Measure Point) [IsProbabilityMeasure μ]

lemma sum_mass {δ : ℝ} (h : 0 < δ) (P : Finset Cell) :
    ∑ Q ∈ P, μ.real (square δ Q) = μ.real (⋃ Q ∈ P, square δ Q) := by
  refine (measureReal_biUnion_finset (fun i _ j _ hij => ?_)
    (fun Q _ => square_measurable h Q)).symm
  exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)


open scoped Classical

def witnesses (n : ℕ) (D : Finset ℝ) (G : ℝ → Set Point) (Q : Cell) :=
  D.filter fun c => ∃ p ∈ G c, p ∈ square (mesh n) Q

def popular (n : ℕ) (D : Finset ℝ) (G : ℝ → Set Point) :=
  (grid n).filter fun Q => (D.card : ℝ) / 6 ≤ (witnesses n D G Q).card

/-- Count the direction-square incidences with the square masses as weights. -/
theorem popular_mass (n : ℕ) {D : Finset ℝ} (hd : D.Nonempty) {G : ℝ → Set Point}
    (hg : ∀ c ∈ D, G c ⊆ unitSquare ∧ 1 / 3 ≤ μ.real (G c)) :
    1 / 5 ≤ ∑ Q ∈ popular n D G, μ.real (square (mesh n) Q) := by
  let m := fun Q => μ.real (square (mesh n) Q)
  let d : ℝ := D.card
  let R := fun Q c => ∃ p ∈ G c, p ∈ square (mesh n) Q
  have hd' : 0 < d := Nat.cast_pos.mpr (card_pos.mpr hd)
  have lower : d * (1 / 3) ≤ ∑ Q ∈ grid n, (witnesses n D G Q).card * m Q := by
    calc
      _ = ∑ _c ∈ D, (1 / 3 : ℝ) := by simp [d]
      _ ≤ ∑ c ∈ D, ∑ Q ∈ grid n, if R Q c then m Q else 0 := by
        refine sum_le_sum fun c hc => ?_
        rw [← sum_filter]
        refine (hg c hc).2.trans ((measureReal_mono ?_ (measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le _ (square (mesh n))))
        intro p hp
        exact Set.mem_iUnion₂.mpr ⟨index (mesh n) p,
          mem_filter.mpr ⟨grid_covers n ((hg c hc).1 hp), p, hp, rfl⟩, rfl⟩
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun Q _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        rfl
  have upper : (∑ Q ∈ grid n, (witnesses n D G Q).card * m Q) ≤
      d / 6 * (∑ Q ∈ grid n, m Q) + 5 * d / 6 * (∑ Q ∈ popular n D G, m Q) := by
    unfold popular
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Q _ => ?_
    have hq : 0 ≤ m Q := measureReal_nonneg
    have hc : ((witnesses n D G Q).card : ℝ) ≤ d :=
      Nat.cast_le.mpr (card_filter_le _ _)
    split
    · nlinarith
    · nlinarith
  have total : (∑ Q ∈ grid n, m Q) ≤ 1 :=
    (sum_mass μ (mesh_pos n) (grid n)).trans_le measureReal_le_one
  change 1 / 5 ≤ ∑ Q ∈ popular n D G, m Q
  apply le_of_mul_le_mul_left _ hd'
  linarith [mul_le_mul_of_nonneg_left total hd'.le]

/-- A layer-cake bound truncated at the m-th dyadic threshold. -/
lemma dyadic_layers (x : ℝ) (hx : x ≤ 1) (m : ℕ) :
    x ≤ mesh m + ∑ j ∈ range m, if mesh (j+1) ≤ x then mesh (j+1) else 0 := by
  induction m with
  | zero => simpa [mesh] using hx
  | succ m ih =>
    rw [sum_range_succ]
    split
    · have h : mesh m = 2 * mesh (m+1) := by
        unfold mesh
        rw [pow_succ]
        field_simp
      linarith
    · have hn : 0 ≤ ∑ j ∈ range m, if mesh (j+1) ≤ x then mesh (j+1) else 0 :=
        sum_nonneg fun j _ => by split <;> first | exact (mesh_pos _).le | rfl
      linarith


/-- Keep a superlevel set of popular squares. Only a lower bound on
each mass is needed, so the layers need not be disjoint. -/
theorem select_squares {n : ℕ} (hn : 0 < n) (hδ : mesh n ≤ 1 / 10)
    {D : Finset ℝ} (hd : D.Nonempty) {G : ℝ → Set Point}
    (hg : ∀ c ∈ D, G c ⊆ unitSquare ∧ 1 / 3 ≤ μ.real (G c)) :
    ∃ (P : Finset Cell) (w : ℝ), P ⊆ popular n D G ∧ P.Nonempty ∧ 0 < w ∧
      1 ≤ 30 * n * (w * P.card) ∧ ∀ Q ∈ P, w ≤ μ.real (square (mesh n) Q) := by
  let S := popular n D G
  let m := fun Q => μ.real (square (mesh n) Q)
  let A := fun j : ℕ => S.filter fun Q => mesh (j+1) ≤ m Q
  let f := fun j : ℕ => mesh (j+1) * (A j).card
  obtain ⟨i,_,hi⟩ := exists_max_image (range (3*n)) f (nonempty_range_iff.mpr (by omega))
  have small : S.card * mesh (3*n) ≤ 1 / 10 := by
    calc
      _ ≤ ((grid n).card : ℝ) * mesh (3*n) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (mesh_pos _).le
      _ = mesh n := by
        rw [grid_card, mesh, mesh, mul_comm 3 n, pow_mul]
        field_simp
      _ ≤ _ := hδ
  have large : 1 / 5 ≤ S.card * mesh (3*n) + (3*n : ℝ) * f i := by
    calc
      _ ≤ ∑ Q ∈ S, m Q := popular_mass μ n hd hg
      _ ≤ ∑ Q ∈ S, (mesh (3*n) +
          ∑ j ∈ range (3*n), if mesh (j+1) ≤ m Q then mesh (j+1) else 0) :=
        sum_le_sum fun Q _ => dyadic_layers (m Q) measureReal_le_one _
      _ = S.card * mesh (3*n) + ∑ j ∈ range (3*n), f j := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ S.card * mesh (3*n) + ∑ _j ∈ range (3*n), f i :=
        add_le_add_right (sum_le_sum hi) _
      _ = _ := by simp
  have bound : 1 ≤ 30 * n * f i := by linarith
  refine ⟨A i, mesh (i+1), filter_subset _ _, ?_, mesh_pos _, bound,
    fun Q hQ => (mem_filter.mp hQ).2⟩
  apply card_pos.mp
  by_contra! h
  have he : (A i).card = 0 := by omega
  norm_num [f, he] at bound


/-- Counting every subfamily meeting a ball is equivalent to counting
the full family of cells that meet the ball. -/
def Spread (n : ℕ) (s ξ : ℝ) (P : Finset Cell) : Prop :=
  ∀ (z : Point) (r : ℝ), mesh n ≤ r → r ≤ 1 →
    ∀ A ⊆ P, (∀ Q ∈ A, Hits (mesh n) Q z r) →
      (A.card : ℝ) ≤ growth n ξ * r ^ s * P.card

def BallBound (n : ℕ) (t ρ : ℝ) : Prop :=
  ∀ (z : Point) (r : ℝ), mesh n ≤ r → r ≤ 1 → μ.real (disk z r) ≤ growth n ρ * r ^ t

lemma growth_one_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ growth n s :=
  one_le_pow₀ (Real.one_le_rpow (by norm_num) hs)

theorem spread_squares {n : ℕ} {t ρ ξ w : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hb : BallBound μ n t ρ) (hscale : 30 * n * (growth n ρ * 4 ^ t) ≤ growth n ξ)
    {P : Finset Cell} (hw : 0 < w) (hl : 1 ≤ 30 * n * (w * P.card))
    (hm : ∀ Q ∈ P, w ≤ μ.real (square (mesh n) Q)) :
    Spread n t ξ P := by
  intro z r hr _ A hA hits
  have hr' := (mesh_pos n).trans_le hr
  have big : μ.real (disk z (4*r)) ≤ growth n ρ * (4*r) ^ t := by
    rcases le_total (4*r) 1 with h | h
    · exact hb z _ (by linarith) h
    · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
        (growth_one_le n hρ) (Real.one_le_rpow h ht))
  have mass : (A.card : ℝ) * w ≤ growth n ρ * (4*r) ^ t := by
    calc
      _ = ∑ _Q ∈ A, w := by simp
      _ ≤ ∑ Q ∈ A, μ.real (square (mesh n) Q) := sum_le_sum fun Q h => hm Q (hA h)
      _ = _ := sum_mass μ (mesh_pos n) A
      _ ≤ μ.real (disk z (4*r)) := by
        refine measureReal_mono ?_ (measure_ne_top μ _)
        exact Set.iUnion₂_subset fun Q h => enlarge (mesh_pos n) hr (hits Q h)
      _ ≤ _ := big
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ growth n ρ * (4*r) ^ t := mass
    _ ≤ growth n ρ * (4*r) ^ t * (30 * n * (w * P.card)) :=
      le_mul_of_one_le_right (mul_nonneg (growth_pos n ρ).le (by positivity)) hl
    _ = 30 * n * (growth n ρ * 4 ^ t) * r ^ t * P.card * w := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr'.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (by positivity)) (by positivity)) hw.le


/-! Parameter squares and the tube count. -/

def proj (c : ℝ) (p : Point) : ℝ := p.2 + c * p.1

def tube (n : ℕ) (c : ℝ) (p : Point) : Cell :=
  index (mesh n) (-c, proj c p)

def Incident (n : ℕ) (Q T : Cell) : Prop :=
  ∃ p ∈ square (mesh n) Q, ∃ v ∈ square (mesh n) T, p.2 = v.1 * p.1 + v.2

def ValidSlope (n : ℕ) (T : Cell) : Prop :=
  ∀ v ∈ square (mesh n) T, v.1 ∈ Set.Ico (-1 : ℝ) 1

structure Directions (n : ℕ) (κ L : ℝ) (D : Finset ℝ) : Prop where
  nonempty : D.Nonempty
  slopes : ∀ c ∈ D, c ∈ Set.Ioo (-1 : ℝ) 1
  separated : ∀ c ∈ D, ∀ b ∈ D, c ≠ b → mesh n ≤ |c - b|
  count : ∀ (a l : ℝ), mesh n ≤ l → ∀ S ⊆ D, (∀ c ∈ S, c ∈ Set.Icc a (a+l)) →
    (S.card : ℝ) ≤ L * l ^ κ * D.card

lemma incident_tube {n : ℕ} {p : Point} {Q : Cell} (hp : p ∈ square (mesh n) Q) (c : ℝ) :
    Incident n Q (tube n c p) := by
  refine ⟨p, hp, (-c, proj c p), rfl, ?_⟩
  simp only [proj]
  ring

lemma valid_tube (n : ℕ) {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) (p : Point) :
    ValidSlope n (tube n c p) := by
  intro v hv
  have he : bin (mesh n) v.1 = bin (mesh n) (-c) :=
    congrArg Prod.fst (show index (mesh n) v = tube n c p from hv)
  have lower : -(2 ^ n : ℤ) ≤ bin (mesh n) (-c) := by
    rw [bin, Int.le_floor, mesh, one_div, div_inv_eq_mul]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right hc.2 (by positivity : 0 < (2 : ℝ) ^ n)]
  have upper : bin (mesh n) (-c) < (2 ^ n : ℤ) := by
    rw [bin, Int.floor_lt, mesh, one_div, div_inv_eq_mul]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right hc.1 (by positivity : 0 < (2 : ℝ) ^ n)]
  rw [← he, bin, Int.le_floor, mesh, one_div, div_inv_eq_mul] at lower
  rw [← he, bin, Int.floor_lt, mesh, one_div, div_inv_eq_mul] at upper
  push_cast at lower upper
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℝ) ^ n)
    linarith
  · apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2 : ℝ) ^ n)
    linarith

variable {n : ℕ} {κ L ξ : ℝ} {D S : Finset ℝ}

lemma distinct_tubes (hd : Directions n κ L D) (hs : S ⊆ D) (p : ℝ → Point) :
    (S.image fun c => tube n c (p c)).card = S.card := by
  apply card_image_of_injOn
  intro c hc b hb e
  have he : bin (mesh n) (-c) = bin (mesh n) (-b) := congrArg Prod.fst e
  have h := bin_close (mesh_pos n) he
  rw [show -c - -b = -(c-b) by ring, abs_neg] at h
  exact by_contradiction fun hne => (hd.separated c (hs hc) b (hs hb) hne).not_gt h

theorem spread_tubes (hd : Directions n κ L D) (hs : S ⊆ D) (hL : 0 ≤ L)
    (hsize : (D.card : ℝ) / 6 ≤ S.card) (hscale : 6 * L * 4 ^ κ ≤ growth n ξ)
    (p : ℝ → Point) : Spread n κ ξ (S.image fun c => tube n c (p c)) := by
  intro z r hr _ A hA hits
  have hr' := (mesh_pos n).trans_le hr
  let V := D.filter fun c => c ∈ Set.Icc (-z.1 - 2*r) (-z.1 - 2*r + 4*r)
  have sub : A ⊆ V.image fun c => tube n c (p c) := by
    intro T hT
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hA hT)
    obtain ⟨q,hq,hb⟩ := hits _ hT
    have e : bin (mesh n) (-c) = bin (mesh n) q.1 :=
      congrArg Prod.fst (show tube n c (p c) = index (mesh n) q from Eq.symm hq)
    have h := abs_lt.mp (near_center (mesh_pos n) hr e (disk_bounds hr' hb).1)
    exact mem_image.mpr ⟨c, mem_filter.mpr ⟨hs hc, by constructor <;> linarith⟩, rfl⟩
  rw [distinct_tubes hd hs]
  calc
    _ ≤ (V.card : ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
    _ ≤ L * (4*r)^κ * D.card := hd.count (-z.1-2*r) _ (by linarith) V
      (filter_subset _ _) fun c hc => (mem_filter.mp hc).2
    _ ≤ L * (4*r)^κ * (6 * S.card) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6 * L * 4 ^ κ * r ^ κ * S.card := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr'.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (by positivity)) (by positivity)


/-- The left endpoints determine closed covering intervals of length δ. -/
def Covered (n : ℕ) (c : ℝ) (G : Set Point) (C : Finset ℝ) : Prop :=
  ∀ p ∈ G, ∃ a ∈ C, proj c p ∈ Set.Icc a (a + mesh n)

lemma two_bins {δ a b : ℝ} (h : 0 < δ) (hb : b ∈ Set.Icc a (a+δ)) :
    bin δ b = bin δ a ∨ bin δ b = bin δ a + 1 := by
  have ha := (bin_iff h).mp (show bin δ a = bin δ a from rfl)
  have hlo : bin δ a ≤ bin δ b := by
    unfold bin
    rw [Int.le_floor, le_div_iff₀ h]
    exact ha.1.trans hb.1
  have hhi : bin δ b < bin δ a + 2 := by
    unfold bin
    rw [Int.floor_lt, div_lt_iff₀ h]
    push_cast
    unfold bin at ha
    linarith [hb.2, ha.2]
  omega

def candidates (n : ℕ) (c a : ℝ) : Finset Cell :=
  {(bin (mesh n) (-c), bin (mesh n) a), (bin (mesh n) (-c), bin (mesh n) a + 1)}

def catalogue (n : ℕ) (D : Finset ℝ) (C : ℝ → Finset ℝ) : Finset Cell :=
  D.biUnion fun c => (C c).biUnion (candidates n c)

lemma tube_mem {C : ℝ → Finset ℝ} {c : ℝ} {p : Point} {G : Set Point}
    (hc : c ∈ D) (hcov : Covered n c G (C c)) (hp : p ∈ G) :
    tube n c p ∈ catalogue n D C := by
  obtain ⟨a, ha, h⟩ := hcov p hp
  refine mem_biUnion.mpr ⟨c, hc, mem_biUnion.mpr ⟨a, ha, ?_⟩⟩
  simpa [tube, index, candidates] using two_bins (mesh_pos n) h

theorem catalogue_bound {C : ℝ → Finset ℝ} {B : ℝ}
    (hc : ∀ c ∈ D, ((C c).card : ℝ) ≤ B) :
    ((catalogue n D C).card : ℝ) ≤ D.card * (2 * B) := by
  calc
    _ ≤ ((∑ c ∈ D, ((C c).biUnion (candidates n c)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _c ∈ D, 2 * B := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun c h => ?_
      have he : ((C c).biUnion (candidates n c)).card ≤ 2 * (C c).card := by
        refine card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _a ∈ C c, 2 := sum_le_sum fun a _ => by
            unfold candidates
            exact card_le_two
          _ = _ := by simp [mul_comm]
      exact (Nat.cast_le.mpr he).trans (by push_cast; linarith [hc c h])
    _ = _ := by simp

/-- All the local hypotheses on the family assigned to one spatial square. -/
structure Assignment (n : ℕ) (κ ξ : ℝ) (M : ℕ) (Q : Cell) (T : Finset Cell) : Prop where
  size : T.card = M
  spread : Spread n κ ξ T
  geometry : ∀ U ∈ T, ValidSlope n U ∧ Incident n Q U

def quota (D : Finset ℝ) := ⌈(D.card : ℝ) / 6⌉₊

lemma quota_pos (hd : D.Nonempty) : 0 < quota D := by
  have h : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hd)
  exact Nat.cast_pos (α := ℝ) |>.mp ((div_pos h (by norm_num : (0 : ℝ) < 6)).trans_le
    (Nat.le_ceil _))

theorem assign_square (hd : Directions n κ L D) (hL : 0 ≤ L)
    (hscale : 6 * L * 4 ^ κ ≤ growth n ξ)
    {G : ℝ → Set Point} {C : ℝ → Finset ℝ}
    (hc : ∀ c ∈ D, Covered n c (G c) (C c))
    {Q : Cell} (hq : Q ∈ popular n D G) :
    ∃ T ⊆ catalogue n D C, Assignment n κ ξ (quota D) Q T := by
  have hle : quota D ≤ (witnesses n D G Q).card :=
    Nat.ceil_le.mpr (mem_filter.mp hq).2
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq hle
  have sub : S ⊆ D := hs.trans (filter_subset _ _)
  have hw : ∀ c ∈ S, ∃ p ∈ G c, p ∈ square (mesh n) Q :=
    fun c h => (mem_filter.mp (hs h)).2
  let p := fun c => Classical.epsilon (fun z => z ∈ G c ∧ z ∈ square (mesh n) Q)
  have hp (c) (h : c ∈ S) : p c ∈ G c ∧ p c ∈ square (mesh n) Q :=
    Classical.epsilon_spec (hw c h)
  refine ⟨S.image fun c => tube n c (p c), ?_,
    (distinct_tubes hd sub p).trans hcard, spread_tubes hd sub hL ?_ hscale p, ?_⟩
  · intro U hU
    obtain ⟨c,h,rfl⟩ := mem_image.mp hU
    exact tube_mem (sub h) (hc c (sub h)) (hp c h).1
  · rw [hcard]
    exact Nat.le_ceil _
  · intro U hU
    obtain ⟨c,h,rfl⟩ := mem_image.mp hU
    exact ⟨valid_tube n (hd.slopes c (sub h)) _, incident_tube (hp c h).2 c⟩

#print axioms popular_mass
#print axioms select_squares
#print axioms spread_squares
#print axioms spread_tubes
#print axioms catalogue_bound
#print axioms assign_square

end Exceptional
