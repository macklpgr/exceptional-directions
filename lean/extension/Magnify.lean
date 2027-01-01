import Prune

open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Exceptional

def Spaced (m : ℕ) (P : Finset ℝ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → mesh m ≤ |x-y|

variable {m n ℓ : ℕ} {κ α t η : ℝ} {P : Finset ℝ}

lemma spaced_card (h : Spaced n P) (hP : ∀ x ∈ P, x ∈ Set.Ico (0:ℝ) 1) :
    P.card ≤ 2^n := by
  let I := Ico (0:ℤ) ((2^n : ℕ) : ℤ)
  have sub : P.image (bin (mesh n)) ⊆ I := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (grid_covers n (p := (x,x)) ⟨hP _ hx,hP _ hx⟩)).1
  have e : (P.image (bin (mesh n))).card = P.card :=
    card_image_of_injOn fun x hx y hy he => by
      by_contra ne
      exact (bin_close (mesh_pos _) he).not_ge (h x hx y hy ne)
  rw [← e]
  have ci : I.card = 2^n := by rw [Int.card_Ico,sub_zero,Int.toNat_natCast]
  exact (card_le_card sub).trans_eq ci

lemma strict_round {r : ℝ} (hr : mesh n ≤ r) (hr' : r < 1) :
    ∃ k ≤ n, r < mesh k ∧ mesh k ≤ 2*r := by
  let S := (range (n+1)).filter (fun k => r < mesh k)
  have hs : S.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, by simpa [mesh] using hr'⟩⟩
  let k := S.max' hs
  obtain ⟨hk,he⟩ := mem_filter.mp (S.max'_mem hs)
  have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  refine ⟨k,le,he,?_⟩
  change r < mesh k at he
  have lt : k < n := le.lt_of_ne (fun h => by rw [h] at he; exact he.not_ge hr)
  have e : mesh k = 2 * mesh (k+1) := by unfold mesh; rw [pow_succ]; field_simp
  by_contra! hh
  have : k+1 ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by linarith⟩)
  omega

def Fits (m : ℕ) (P : Finset ℝ) := ∃ b : ℝ, ∀ x ∈ P, x ∈ Set.Ico b (b+mesh m)

lemma best_interval (hP : ∀ x ∈ P, x ∈ Set.Ico (0:ℝ) 1) (κ : ℝ) (m : ℕ) :
    ∃ ℓ n : ℕ, ℓ+n=m ∧ ∃ Q ⊆ P, Fits ℓ Q ∧
      (P.card : ℝ) ≤ growth ℓ κ * Q.card ∧
      ∀ k ≤ n, ∀ V ⊆ Q, Fits (ℓ+k) V → growth k κ * V.card ≤ (Q.card : ℝ) := by
  let S := ((range (m+1)) ×ˢ P.powerset).filter fun p => Fits p.1 p.2
  have root : (0,P) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨by simp,mem_powerset.mpr Subset.rfl⟩,
    0,fun x hx => by simpa [mesh] using hP x hx⟩
  obtain ⟨⟨ℓ,Q⟩,h,hmax⟩ := exists_max_image S (fun p => growth p.1 κ * p.2.card) ⟨_,root⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨h3,h4⟩ := mem_product.mp h1
  have le : ℓ ≤ m := Nat.le_of_lt_succ (mem_range.mp h3)
  have sub := mem_powerset.mp h4
  refine ⟨ℓ,m-ℓ,by omega,Q,sub,h2,?_,?_⟩
  · simpa [growth] using hmax _ root
  intro k hk V hv hf
  have hh : (ℓ+k,V) ∈ S := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_powerset.mpr (hv.trans sub)⟩,hf⟩
  apply le_of_mul_le_mul_left _ (growth_pos ℓ κ)
  rw [← mul_assoc,show growth ℓ κ * growth k κ = growth (ℓ+k) κ by simp [growth,pow_add]]
  exact hmax _ hh

lemma rescale_directions (hκ : 0 < κ) (hsep : Spaced (ℓ+n) P) (hp : P.Nonempty)
    (hf : Fits ℓ P)
    (hmax : ∀ k ≤ n, ∀ V ⊆ P, Fits (ℓ+k) V → growth k κ * V.card ≤ (P.card : ℝ)) :
    ∃ a ∈ P, ∃ D : Finset ℝ, Directions n κ (2^κ) D ∧
      D.card = P.card ∧ ∀ c ∈ D, a+mesh ℓ*c ∈ P := by
  obtain ⟨a,ha,low⟩ := exists_min_image P id hp
  obtain ⟨b,hb⟩ := hf
  let f := fun x => (x-a)/mesh ℓ
  let g := fun c => a + mesh ℓ*c
  let D := P.image f
  have mp := mesh_pos ℓ
  have gf (x) : g (f x) = x := by unfold g f; rw [mul_div_cancel₀ _ mp.ne']; ring
  have sub (c) (hc : c ∈ D) : g c ∈ P := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    rwa [gf]
  have bounds (c) (hc : c ∈ D) : c ∈ Set.Ico (0:ℝ) 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact ⟨div_nonneg (sub_nonneg.mpr (low _ hx)) mp.le,
      (div_lt_iff₀ mp).mpr (by linarith [(hb x hx).2,(hb a ha).1])⟩
  have gi : Function.Injective g := fun _ _ e => mul_left_cancel₀ mp.ne' (add_left_cancel e)
  have cd : D.card = P.card := card_image_of_injective _ (Function.LeftInverse.injective gf)
  refine ⟨a,ha,D,⟨hp.image f,fun c hc => ⟨by linarith [(bounds c hc).1],(bounds c hc).2⟩,?_,?_⟩,cd,sub⟩
  · intro c hc d hd ne
    have hh := hsep _ (sub c hc) _ (sub d hd) (gi.ne ne)
    rw [mesh_mul, show g c - g d = mesh ℓ*(c-d) by unfold g; ring,abs_mul,abs_of_pos mp] at hh
    exact le_of_mul_le_mul_left hh mp
  intro x r hr V hv hm
  rw [cd]
  by_cases h : r < 1
  · obtain ⟨k,hk,lo,hi⟩ := strict_round hr h
    have fit : Fits (ℓ+k) (V.image g) := by
      refine ⟨g x,?_⟩
      intro y hy
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      unfold g
      rw [mesh_mul]
      constructor
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (hm c hc).1 mp.le) _
      · linarith [mul_lt_mul_of_pos_left ((hm c hc).2.trans_lt (add_lt_add_right lo x)) mp]
    have hh := hmax k hk _ (fun y hy => by
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      exact sub c (hv hc)) fit
    rw [card_image_of_injective _ gi] at hh
    calc
      _ = growth k (-κ) * (growth k κ * V.card) := by
        rw [← mul_assoc,← growth_add,neg_add_cancel]; simp [growth]
      _ ≤ growth k (-κ) * P.card := mul_le_mul_of_nonneg_left hh (growth_pos _ _).le
      _ ≤ _ := by
        rw [growth_eq,neg_neg,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ((mesh_pos _).trans_le hr).le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mesh_pos k).le hi hκ.le) (by positivity)
  · have h1 := Real.one_le_rpow (le_of_not_gt h) hκ.le
    have h2 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hκ.le
    exact (Nat.cast_le.mpr ((card_le_card hv).trans_eq cd)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h2 h1))

theorem magnify (hκ : 0 < κ) (hκα : κ ≤ α/2) (hP : ∀ x ∈ P, x ∈ Set.Ico (0:ℝ) 1)
    (hsep : Spaced m P) (hsize : growth m α ≤ P.card) :
    ∃ ℓ n : ℕ, ℓ+n=m ∧ α*((ℓ:ℝ)+n)/2 ≤ n ∧ ∃ a ∈ P, ∃ D : Finset ℝ,
      Directions n κ (2^κ) D ∧ ∀ c ∈ D, a+mesh ℓ*c ∈ P := by
  obtain ⟨ℓ,n,rfl,Q,hq,hf,hc,hmax⟩ := best_interval hP κ m
  have qp : Q.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right
    (((growth_pos _ _).trans_le hsize).trans_le hc) (growth_pos _ _).le))
  obtain ⟨a,ha,D,hd,cd,sub⟩ := rescale_directions hκ
    (fun x hx y hy => hsep x (hq hx) y (hq hy)) qp hf hmax
  refine ⟨ℓ,n,rfl,?_,a,hq ha,D,hd,fun c he => hq (sub c he)⟩
  have upper : Q.card ≤ 2^n := by
    obtain ⟨b,hb⟩ := hf
    let f := fun x => (x-b)/mesh ℓ
    have mp := mesh_pos ℓ
    have inj : Function.Injective f := fun _ _ e =>
      by unfold f at e; field_simp at e; linarith
    rw [← card_image_of_injective Q inj]
    apply spaced_card (n := n)
    · intro x hx y hy ne
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      have sep := hsep v (hq hv) w (hq hw) (fun e => ne (congrArg f e))
      rw [mesh_mul] at sep
      unfold f
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos mp,le_div_iff₀ mp,mul_comm]
      exact sep
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact ⟨div_nonneg (sub_nonneg.mpr (hb v hv).1) mp.le,
        (div_lt_iff₀ mp).mpr (by linarith [(hb v hv).2])⟩
  have h := (hsize.trans hc).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr upper) (growth_pos _ _).le)
  rw [growth_exp,growth_exp,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h
  have e : ((ℓ:ℝ)+n)*α ≤ (ℓ:ℝ)*κ+n := by
    by_contra! he
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) he
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast] at hh
    exact hh.not_ge h
  linarith [mul_le_mul_of_nonneg_left hκα (Nat.cast_nonneg (α := ℝ) ℓ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hκ.le,
    mul_le_mul_of_nonneg_left hκα (Nat.cast_nonneg (α := ℝ) n)]

#print axioms magnify
end Exceptional
