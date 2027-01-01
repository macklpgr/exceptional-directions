import Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Real
open scoped Classical
noncomputable section
namespace Exceptional

/-- One representative of every unoriented direction, measured from the vertical. -/
def angles := Set.Ico (-(π/2)) (π/2)

def orth (θ : ℝ) (p : Point) : ℝ := sin θ * p.1 + cos θ * p.2

def Eset (K : Set Point) (s : ℝ) :=
  {θ ∈ angles | PackLe (orth θ '' K) s}

def Emeasure (μ : Measure Point) (s : ℝ) :=
  {θ ∈ angles | ∀ w > s, ∃ A : Set Point, MeasurableSet A ∧ μ A ≠ 0 ∧ PackLe (orth θ '' A) w}

variable {s t α : ℝ} {E S : Set ℝ} {θ : ℝ} {K : Set Point}

lemma arctan_bound (x y : ℝ) : |arctan x-arctan y| ≤ 1*|x-y| := by
  have h (z : ℝ) (_ : z ∈ Set.univ) : ‖deriv arctan z‖ ≤ (1:ℝ) := by
    rw [(hasDerivAt_arctan z).deriv,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (by linarith [sq_nonneg z])
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hasDerivAt_arctan z).differentiableAt) h (Set.mem_univ y) (Set.mem_univ x)

lemma slope_packing (hθ : θ ∈ Set.Ioo (-(π/2)) (π/2)) (h : PackLe (orth θ '' K) s) :
    PackLe (proj (tan θ) '' K) s := by
  have hc := (cos_pos_of_mem_Ioo hθ).ne'
  refine (h.lip (f := fun x => (cos θ)⁻¹*x) (abs_nonneg (cos θ)⁻¹)
    (fun x y => by rw [← mul_sub,abs_mul])).subset ?_
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨p,hp,rfl⟩,?_⟩
  rw [proj,orth,tan_eq_sin_div_cos]
  field_simp
  ring

lemma angles_packing (hα : 0 ≤ α) (hs : PackLe S α) (sub : E ⊆ angles)
    (h : ∀ θ ∈ E, θ ∈ Set.Ioo (-(π/2)) (π/2) → tan θ ∈ S) :
    PackLe E α := by
  intro v hv
  obtain ⟨T,ht,sub',box⟩ := (hs.lip zero_le_one arctan_bound) v hv
  refine ⟨insert {-(π/2)} T,ht.insert _,?_,?_⟩
  · intro θ he
    rcases (sub he).1.eq_or_lt with e|lt
    · exact ⟨_,Set.mem_insert _ _,e.symm⟩
    have hi := (sub he).2
    obtain ⟨A,ha,mem⟩ := sub' ⟨tan θ,h θ he ⟨lt,hi⟩,arctan_tan lt hi⟩
    exact ⟨A,Set.mem_insert_of_mem _ ha,mem⟩
  · intro A ha
    rcases Set.mem_insert_iff.mp ha with rfl|he
    · refine ⟨1,zero_le_one,fun m => ⟨{-(π/2)},by simpa using growth_one_le m (hα.trans hv.le),?_⟩⟩
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨_,Finset.mem_singleton_self _,le_rfl,by linarith [mesh_pos m]⟩
    · exact box _ he

lemma set_angles (hα : 0 ≤ α) (h : PackLe (ExceptionalSet K s) α) :
    PackLe (Eset K s) α :=
  angles_packing hα h (fun _ he => he.1) fun _ he hθ => slope_packing hθ he.2

lemma measure_angles {μ : Measure Point} (hα : 0 ≤ α) (h : PackLe (ExceptionalMeasure μ s) α) :
    PackLe (Emeasure μ s) α := by
  refine angles_packing hα h (fun _ he => he.1) ?_
  intro θ he hθ w hw
  obtain ⟨A,hm,hp,ha⟩ := he.2 w hw
  exact ⟨A,hm,hp,slope_packing hθ ha⟩

theorem orthogonal_bounds (ht : 0 < t) (ht' : t < 2) (hα : 0 < α) (hα' : α < 1)
    (rw : IncidenceRange t) :
    ∃ b > 0, (∀ (μ : Measure Point) [IsProbabilityMeasure μ], Lower μ t →
        PackLe (Emeasure μ (t/2+b)) α) ∧
      ∀ K : Set Point, FrostSource K t → PackLe (Eset K (t/2+b)) α := by
  obtain ⟨b,hb,hm,hs⟩ := uniform_theorems ht ht' hα hα' rw
  exact ⟨b,hb,fun μ _ h => measure_angles hα.le (hm μ h),fun K h => set_angles hα.le (hs K h)⟩

theorem measure_theorem (ht : 0 < t) (ht' : t < 2) (hα : 0 < α) (hα' : α < 1)
    (rw : IncidenceRange t) :
    ∃ b > 0, ∀ (μ : Measure Point) [IsProbabilityMeasure μ], Lower μ t →
      PackLe (Emeasure μ (t/2+b)) α ∧ PackLe (Emeasure μ (t/2)) 0 := by
  obtain ⟨b,hb,hm,_⟩ := orthogonal_bounds ht ht' hα hα' rw
  exact ⟨b,hb,fun μ _ h => ⟨hm μ h,measure_angles le_rfl (measure_endpoint ht ht' rw h)⟩⟩

/-- External analytic-set input in a form independent of projections. -/
def AnalyticFrostman : Prop :=
  ∀ K : Set Point, AnalyticSet K → ∀ s : ℝ, 0 < s → ENNReal.ofReal s < dimH K →
    ∃ μ : Measure Point, IsProbabilityMeasure μ ∧ μ K ≠ 0 ∧ RegularPart μ s Set.univ

lemma frost_of_analytic (af : AnalyticFrostman) (ha : AnalyticSet K)
    (hk : ENNReal.ofReal t ≤ dimH K) : FrostSource K t :=
  fun s hs hst => af K ha s hs
    (((ENNReal.ofReal_lt_ofReal_iff (hs.trans hst)).mpr hst).trans_le hk)

theorem set_theorem (ht : 0 < t) (ht' : t < 2) (hα : 0 < α) (hα' : α < 1)
    (rw : IncidenceRange t) (af : AnalyticFrostman) :
    ∃ b > 0, ∀ K : Set Point, AnalyticSet K → ENNReal.ofReal t ≤ dimH K →
      PackLe (Eset K (t/2+b)) α ∧ PackLe (Eset K (t/2)) 0 := by
  obtain ⟨b,hb,_,hs⟩ := orthogonal_bounds ht ht' hα hα' rw
  refine ⟨b,hb,?_⟩
  intro K ha hk
  have f := frost_of_analytic af ha hk
  exact ⟨hs K f,set_angles le_rfl (set_endpoint ht ht' rw f)⟩

#print axioms orthogonal_bounds
#print axioms measure_theorem
#print axioms set_theorem
end Exceptional
