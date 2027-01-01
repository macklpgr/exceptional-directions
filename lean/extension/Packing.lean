import Magnify

open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Exceptional

/-- A uniform bound on interval covers at all dyadic scales. -/
def Box (E : Set ℝ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∃ V : Finset ℝ, (V.card : ℝ) ≤ C*growth m s ∧
    ∀ x ∈ E, ∃ b ∈ V, x ∈ Set.Icc b (b+mesh m)

/-- Countable-cover formulation of packing dimension at most s. -/
def PackLe (S : Set ℝ) (s : ℝ) : Prop :=
  ∀ v > s, ∃ T : Set (Set ℝ), T.Countable ∧ S ⊆ ⋃₀ T ∧ ∀ E ∈ T, Box E v

variable {S E : Set ℝ} {s t α κ η ρ : ℝ}

lemma PackLe.subset (h : PackLe S s) (he : E ⊆ S) : PackLe E s := by
  intro v hv
  obtain ⟨T,hc,hs,hb⟩ := h v hv
  exact ⟨T,hc,he.trans hs,hb⟩

lemma pack_cover {ι : Type} [Countable ι] (F : ι → Set ℝ)
    (h : ∀ i, PackLe (F i) s) (he : ∀ x ∈ E, ∃ i, x ∈ F i) : PackLe E s := by
  intro v hv
  choose T hc hs hb using fun i => h i v hv
  refine ⟨⋃ i, T i,Set.countable_iUnion hc,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := he x hx
    obtain ⟨A,ha,hx⟩ := hs i hi
    exact ⟨A,Set.mem_iUnion.mpr ⟨i,ha⟩,hx⟩
  · intro A ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    exact hb i A hi

lemma net (hS : S ⊆ Set.Ico (0:ℝ) 1) (m : ℕ) :
    ∃ P : Finset ℝ, (∀ x ∈ P, x ∈ S) ∧ Spaced m P ∧ ∀ x ∈ S, ∃ y ∈ P, |x-y| < mesh m := by
  let R := fun k : ℕ => ∃ P : Finset ℝ, (∀ x ∈ P, x ∈ S) ∧ Spaced m P ∧ P.card = k
  have rz : R 0 := ⟨∅,by simp,by simp [Spaced],rfl⟩
  obtain ⟨P,hp,hs,hc⟩ := Nat.findGreatest_spec (Nat.zero_le (2^m)) rz
  refine ⟨P,hp,hs,?_⟩
  intro x hx
  by_contra! he
  have ne : x ∉ P := by
    intro h
    have e := he x h
    simp only [sub_self,abs_zero] at e
    exact (mesh_pos m).not_ge e
  have sp : Spaced m (insert x P) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | hA <;> rcases mem_insert.mp hb with rfl | hb
    · contradiction
    · exact he _ hb
    · rw [abs_sub_comm]; exact he _ hA
    · exact hs _ hA _ hb hab
  have su : ∀ a ∈ insert x P, a ∈ S := by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact hx
    · exact hp a h
  have hi : R (insert x P).card := ⟨_,su,sp,rfl⟩
  have h := Nat.le_findGreatest (spaced_card sp fun y hy => hS (su _ hy)) hi
  rw [card_insert_of_notMem ne,← hc] at h
  omega

lemma pack_of_spaced (hS : S ⊆ Set.Ico (0:ℝ) 1) (hα : 0 < α)
    (h : ∀ᶠ m in atTop, ∀ P : Finset ℝ, (∀ x ∈ P, x ∈ S) → Spaced m P →
      growth m α ≤ P.card → False) : PackLe S α := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  intro v hv
  refine ⟨{S},Set.countable_singleton _,by simp,?_⟩
  intro E he
  rw [Set.mem_singleton_iff] at he
  subst E
  refine ⟨2*(2:ℝ)^N,by positivity,?_⟩
  intro m
  obtain ⟨P,hp,hs,hn⟩ := net hS m
  have bound : (P.card : ℝ) ≤ 2^N*growth m v := by
    rcases le_total N m with hm|hm
    · have hc := le_of_not_ge (hN m hm P hp hs)
      refine hc.trans (le_trans ?_ (le_mul_of_one_le_left (growth_pos _ _).le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
      rw [growth_exp,growth_exp]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hv.le (by positivity))
    · have hh := (spaced_card hs fun y hy => hS (hp y hy)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (growth_one_le m (hα.trans hv).le))
      exact_mod_cast hh
  refine ⟨P ∪ P.image (fun y => y-mesh m),?_,?_⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_union_le P (P.image (fun y => y-mesh m))).trans
      (Nat.add_le_add_left card_image_le P.card))
    rw [Nat.cast_add] at hh
    linarith
  · intro x hx
    obtain ⟨y,hy,hd⟩ := hn _ hx
    have e := abs_lt.mp hd
    rcases le_total y x with le|le
    · exact ⟨_,mem_union_left _ hy,le,by linarith [e.2]⟩
    · exact ⟨_,mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩),by linarith [e.1],by linarith⟩

def Uniform (μ : Measure Point) (C v : ℝ) : Set ℝ :=
  {a | a ∈ Set.Ico (0:ℝ) 1 ∧ ∃ A, Witness μ C v a A}

theorem uniform_packing (ht : 0 < t) (hα : 0 < α) (hκ : 0 < κ) (hκα : κ ≤ α/2)
    (rw : RenWang t κ) :
    ∃ η > 0, η < t ∧ ∀ (μ : Measure Point) [IsProbabilityMeasure μ] (C F : ℝ),
      0 ≤ C → 0 ≤ F → Frost μ F (t-η) → PackLe (Uniform μ C (t/2+η)) α := by
  obtain ⟨ρ,hρ,inc⟩ := no_dyadic_strips ht hκ rw
  let η := min (t/2) (min (α*ρ/80) (α*κ/640))
  have hη : 0 < η := by unfold η; positivity
  have e₁ : 40*η/α < ρ := (div_lt_iff₀ hα).mpr (by
    have h : η ≤ α*ρ/80 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [mul_pos hα hρ])
  have e₂ : 40*η/α < κ/8 := (div_lt_iff₀ hα).mpr (by
    have h : η ≤ α*κ/640 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [mul_pos hα hκ])
  refine ⟨η,hη,(min_le_left _ _).trans_lt (by linarith),?_⟩
  intro μ _ C F hC hF hf
  let S := Uniform μ C (t/2+η)
  rcases S.eq_empty_or_nonempty with empty|⟨u,hu⟩
  · intro v _
    exact ⟨∅,Set.countable_empty,by change S ⊆ _; rw [empty]; simp,by simp⟩
  obtain ⟨X,hx⟩ := hu.2
  let T := fun i : ℕ => {a | a ∈ S ∧ 1 ≤ ((i:ℝ)+1)*|u-a|}
  have step : PackLe (S \ {u}) α := by
    apply pack_cover T
    · intro i
      let U := (i:ℝ)+1
      have hU : 1 ≤ U := by unfold U; simp
      let H := C + C*F*(6*U)^(t-η)
      have hc : C ≤ H := le_add_of_nonneg_right (by positivity)
      have hH : C*F*(6*U)^(t-η) ≤ H := le_add_of_nonneg_left hC
      have hl : 1 ≤ (2:ℝ)^κ := Real.one_le_rpow (by norm_num) hκ.le
      obtain ⟨N,hN⟩ := eventually_atTop.1 ((inc _ hl α η H hα hη (hC.trans hc) e₂).and
        (retained_strips ht hη hα hρ e₁ hF hC hU H hH))
      apply pack_of_spaced (S := T i) (fun _ ha => ha.1.1) hα
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((2*(N:ℝ))/α))] with m hm
      intro P hp hs hsize
      obtain ⟨ℓ,n,rfl,scale,a,ha,D,hd,sub⟩ := magnify hκ hκα
        (fun x h => (hp x h).1.1) hs hsize
      have nn : N ≤ n := by
        have he := (div_le_iff₀ hα).mp hm
        rw [Nat.cast_add] at he
        exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
      obtain ⟨Y,hy⟩ := (hp a ha).1.2
      have sep : 1 ≤ U*|u-a| := (hp a ha).2
      have ab (x) (h : x ∈ S) : |x| ≤ 1 := (abs_of_nonneg h.1.1).trans_le h.1.2.le
      obtain ⟨J,R,hj,hb⟩ := (hN n nn).2 ℓ scale μ u a X Y (ab u hu) (ab a (hp a ha).1) sep hf hx hy
      have wit (c) (h : c ∈ D) := (hp _ (sub c h)).1.2
      choose! A hw using wit
      choose! V hv hc' using fun c h => (hw c h).thin (ℓ+n)
      exact (hN n nn).1 ℓ scale μ a J R D A V hj hd (fun j h _ => hb j h)
        (fun c h => ⟨(hw c h).meas,(hw c h).mass⟩) hv
        (fun c h => (hc' c h).trans (mul_le_mul_of_nonneg_right hc (growth_pos _ _).le))
    · intro a ha
      have e : a ≠ u := ha.2
      have pos : 0 < |u-a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))
      obtain ⟨i,hi⟩ := exists_nat_gt (1/|u-a|)
      exact ⟨i,ha.1,by linarith [(div_lt_iff₀ pos).mp hi]⟩
  intro v hv
  obtain ⟨L,hl,sub,box⟩ := step v hv
  refine ⟨insert {u} L,hl.insert _,?_,?_⟩
  · intro x hx
    by_cases he : x = u
    · exact ⟨{u},Set.mem_insert _ _,he⟩
    obtain ⟨E,he,hx⟩ := sub ⟨hx,he⟩
    exact ⟨E,Set.mem_insert_of_mem _ he,hx⟩
  · intro E he
    rcases Set.mem_insert_iff.mp he with rfl|h
    · refine ⟨1,zero_le_one,fun m => ⟨{u},by simpa using growth_one_le m (hα.trans hv).le,?_⟩⟩
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨x,mem_singleton_self _,le_rfl,by linarith [mesh_pos m]⟩
    · exact box _ h

#print axioms uniform_packing
end Exceptional
