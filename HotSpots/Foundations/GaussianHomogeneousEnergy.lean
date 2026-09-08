import HotSpots.Foundations.GaussianHomogeneousMoments

/-! Exact angular expression for the Gaussian energy of a homogeneous extension. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SphereAnalysis

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem norm_smul_direction (u₀ : Polar.UnitSphere d) (x : Space d) :
    ‖x‖ • (Polar.direction u₀ x : Space d) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Polar.direction_coe_of_ne_zero u₀ hx]
    exact norm_smul_normalize x

theorem homogeneous_gradient_norm_direction (u₀ : Polar.UnitSphere d) {x : Space d} (hx : x ≠ 0)
    (hf : ∀ u : Polar.UnitSphere d, DifferentiableAt ℝ f (u : Space d)) :
    ‖gradient (homogeneous f) x‖ ^ 2 =
      (f (Polar.direction u₀ x)) ^ 2 + ‖tangentialGradient f (Polar.direction u₀ x)‖ ^ 2 := by
  have hh := homogeneous_gradient_norm_sq (norm_pos_iff.mpr hx) (Polar.direction u₀ x)
    (hf (Polar.direction u₀ x))
  rwa [norm_smul_direction] at hh

theorem gaussian_ae_ne_zero (hd : 0 < d) : ∀ᵐ x ∂StandardGaussian.probability d, x ≠ (0 : Space d) := by
  rw [ae_iff]
  simpa using StandardGaussian.probability_singleton_zero hd

theorem homogeneous_energy (hd : 0 < d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1))
    (hf : ∀ u : Polar.UnitSphere d, DifferentiableAt ℝ f (u : Space d)) :
    (∫ x, ‖gradient (homogeneous f) x‖ ^ 2 ∂StandardGaussian.probability d) =
      (∫ u : Polar.UnitSphere d, (f u) ^ 2 ∂Polar.sphereProbability d) +
      ∫ u, ‖tangentialGradient f u‖ ^ 2 ∂Polar.sphereProbability d := by
  let u₀ := Polar.baseDirection hd
  have hF : Measurable (fun u : Polar.UnitSphere d => (f u) ^ 2 + ‖tangentialGradient f u‖ ^ 2) :=
    ((sphere_function_continuous hL).measurable.pow_const 2).add
      ((tangentialGradient_measurable f).norm.pow_const 2)
  calc
    _ = ∫ x, (f (Polar.direction u₀ x)) ^ 2 + ‖tangentialGradient f (Polar.direction u₀ x)‖ ^ 2
        ∂StandardGaussian.probability d := by
      apply integral_congr_ae
      filter_upwards [gaussian_ae_ne_zero hd] with x hx
      exact homogeneous_gradient_norm_direction u₀ hx hf
    _ = ∫ u : Polar.UnitSphere d, (f u) ^ 2 + ‖tangentialGradient f u‖ ^ 2 ∂Polar.sphereProbability d :=
      gaussian_direction_integral hd u₀ _ hF.aestronglyMeasurable
    _ = _ := integral_add (sphere_function_memLp_two hd hL).integrable_sq
      (sphere_energy_integrable hd hL hf)

end HotSpots.SphereAnalysis
