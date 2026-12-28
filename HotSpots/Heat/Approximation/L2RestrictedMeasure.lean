import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Restriction and zero extension between an L2 space and its restricted
measure. These constructions assert no weak derivative across a boundary. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Restriction

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ ν : Measure α} {S : Set α} (hS : MeasurableSet S) (hν : ν = μ.restrict S)

def restrict (f : Lp E 2 μ) : Lp E 2 ν :=
  ((Lp.memLp f).mono_measure (hν ▸ Measure.restrict_le_self)).toLp f

theorem restrict_ae (f : Lp E 2 μ) : restrict hν f =ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure (hν ▸ Measure.restrict_le_self)).coeFn_toLp

include hS hν in
theorem extend_memLp (f : Lp E 2 ν) : MemLp (S.indicator (f : α → E)) 2 μ :=
  (memLp_indicator_iff_restrict hS).mpr (hν ▸ Lp.memLp f)

def extend (f : Lp E 2 ν) : Lp E 2 μ := (extend_memLp hS hν f).toLp (S.indicator f)

theorem extend_ae (f : Lp E 2 ν) : extend hS hν f =ᵐ[μ] S.indicator (f : α → E) :=
  (extend_memLp hS hν f).coeFn_toLp

theorem extend_norm (f : Lp E 2 ν) : ‖extend hS hν f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  calc
    (∫ x, ‖extend hS hν f x‖ ^ 2 ∂μ) = ∫ x, S.indicator (fun y => ‖f y‖ ^ 2) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [extend_ae hS hν f] with x hx
      rw [hx]
      by_cases hm : x ∈ S <;> simp [hm]
    _ = ∫ x, ‖f x‖ ^ 2 ∂ν := by
      rw [integral_indicator hS]
      exact congrArg (fun m : Measure α => ∫ x, ‖f x‖ ^ 2 ∂m) hν.symm

theorem restrict_norm_le (f : Lp E 2 μ) : ‖restrict hν f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  calc
    (∫ x, ‖restrict hν f x‖ ^ 2 ∂ν) = ∫ x, ‖f x‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [restrict_ae hν f] with x hx
      rw [hx]
    _ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_mono_measure (hν ▸ Measure.restrict_le_self)
      (Eventually.of_forall fun x => sq_nonneg _) (Lp.memLp f).norm.integrable_sq

theorem extend_inner (f : Lp E 2 ν) (g : Lp E 2 μ) :
    inner ℝ (extend hS hν f) g = ∫ x, inner ℝ (f x) (g x) ∂ν := by
  rw [L2.inner_def]
  calc
    (∫ x, inner ℝ (extend hS hν f x) (g x) ∂μ) =
        ∫ x, S.indicator (fun y => inner ℝ (f y) (g y)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [extend_ae hS hν f] with x hx
      rw [hx]
      by_cases hm : x ∈ S <;> simp [hm]
    _ = _ := by
      rw [integral_indicator hS]
      exact congrArg (fun m : Measure α => ∫ x, inner ℝ (f x) (g x) ∂m) hν.symm

theorem extend_inner_restrict (f : Lp E 2 ν) (g : Lp E 2 μ) :
    inner ℝ (extend hS hν f) g = inner ℝ f (restrict hν g) := by
  rw [extend_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrict_ae hν g] with x hx
  rw [hx]

theorem inner_restrict (f g : Lp E 2 μ) :
    inner ℝ (restrict hν f) (restrict hν g) = ∫ x, inner ℝ (f x) (g x) ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrict_ae hν f, restrict_ae hν g] with x hf hg
  rw [hf, hg]

theorem restrict_eq_of_ae (f : Lp E 2 μ) (g : Lp E 2 ν) (h : g =ᵐ[ν] f) :
    restrict hν f = g := Lp.ext ((restrict_ae hν f).trans h.symm)

end HotSpots.L2Restriction
