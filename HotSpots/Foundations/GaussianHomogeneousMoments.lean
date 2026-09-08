import HotSpots.Foundations.SphereFunctionData

/-! Exact Gaussian moments of the actual homogeneous extension. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SphereAnalysis

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem homogeneous_coordinates (u₀ : Polar.UnitSphere d) (x : Space d) :
    homogeneous f x = ‖x‖ * f (Polar.direction u₀ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Polar.direction_coe_of_ne_zero u₀ hx]
    rfl

theorem gaussian_polar_integral (hd : 0 < d) (u₀ : Polar.UnitSphere d)
    (F : Polar.UnitSphere d × ℝ → ℝ)
    (hF : AEStronglyMeasurable F ((Polar.sphereProbability d).prod (StandardGaussian.radialProbability d))) :
    (∫ x, F (Polar.coordinates u₀ x) ∂StandardGaussian.probability d) =
      ∫ z, F z ∂(Polar.sphereProbability d).prod (StandardGaussian.radialProbability d) := by
  have hm : AEStronglyMeasurable F ((StandardGaussian.probability d).map (Polar.coordinates u₀)) := by
    rwa [StandardGaussian.polar_map hd u₀]
  have hi := integral_map (Polar.coordinates_measurable u₀).aemeasurable hm
  rw [StandardGaussian.polar_map hd u₀] at hi
  exact hi.symm

theorem gaussian_direction_integral (hd : 0 < d) (u₀ : Polar.UnitSphere d)
    (F : Polar.UnitSphere d → ℝ) (hF : AEStronglyMeasurable F (Polar.sphereProbability d)) :
    (∫ x, F (Polar.direction u₀ x) ∂StandardGaussian.probability d) =
      ∫ u, F u ∂Polar.sphereProbability d := by
  have hm : AEStronglyMeasurable F ((StandardGaussian.probability d).map (Polar.direction u₀)) := by
    rwa [StandardGaussian.direction_map hd u₀]
  have hi := integral_map (Polar.direction_measurable u₀).aemeasurable hm
  rw [StandardGaussian.direction_map hd u₀] at hi
  exact hi.symm

theorem homogeneous_integral (hd : 0 < d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1)) :
    (∫ x, homogeneous f x ∂StandardGaussian.probability d) =
      (∫ u : Polar.UnitSphere d, f u ∂Polar.sphereProbability d) *
      (∫ r, r ∂StandardGaussian.radialProbability d) := by
  let : IsProbabilityMeasure (Polar.sphereProbability d) := Polar.sphereProbability_isProbability hd
  let : IsProbabilityMeasure (StandardGaussian.radialProbability d) :=
    StandardGaussian.radialProbability_isProbability hd
  let u₀ := Polar.baseDirection hd
  have hF : Measurable (fun z : Polar.UnitSphere d × ℝ => f z.1 * z.2) :=
    ((sphere_function_continuous hL).measurable.comp measurable_fst).mul measurable_snd
  calc
    _ = ∫ x, f (Polar.direction u₀ x) * ‖x‖ ∂StandardGaussian.probability d := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change homogeneous f x = f (Polar.direction u₀ x) * ‖x‖
        rw [homogeneous_coordinates u₀ x]
        ring
    _ = ∫ z : Polar.UnitSphere d × ℝ, f z.1 * z.2
        ∂(Polar.sphereProbability d).prod (StandardGaussian.radialProbability d) :=
      gaussian_polar_integral hd u₀ _ hF.aestronglyMeasurable
    _ = _ := integral_prod_mul (μ := Polar.sphereProbability d)
      (ν := StandardGaussian.radialProbability d) (fun u : Polar.UnitSphere d => f u) (fun r : ℝ => r)

theorem homogeneous_second_moment (hd : 0 < d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1)) :
    (∫ x, (homogeneous f x) ^ 2 ∂StandardGaussian.probability d) =
      (d : ℝ) * ∫ u : Polar.UnitSphere d, (f u) ^ 2 ∂Polar.sphereProbability d := by
  let : IsProbabilityMeasure (Polar.sphereProbability d) := Polar.sphereProbability_isProbability hd
  let : IsProbabilityMeasure (StandardGaussian.radialProbability d) :=
    StandardGaussian.radialProbability_isProbability hd
  let u₀ := Polar.baseDirection hd
  have hF : Measurable (fun z : Polar.UnitSphere d × ℝ => (f z.1) ^ 2 * z.2 ^ 2) :=
    (((sphere_function_continuous hL).measurable.comp measurable_fst).pow_const 2).mul
      (measurable_snd.pow_const 2)
  calc
    _ = ∫ x, (f (Polar.direction u₀ x)) ^ 2 * ‖x‖ ^ 2 ∂StandardGaussian.probability d := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (homogeneous f x) ^ 2 = (f (Polar.direction u₀ x)) ^ 2 * ‖x‖ ^ 2
        rw [homogeneous_coordinates u₀ x]
        ring
    _ = ∫ z : Polar.UnitSphere d × ℝ, (f z.1) ^ 2 * z.2 ^ 2
        ∂(Polar.sphereProbability d).prod (StandardGaussian.radialProbability d) :=
      gaussian_polar_integral hd u₀ _ hF.aestronglyMeasurable
    _ = _ := by
      rw [integral_prod_mul (μ := Polar.sphereProbability d) (ν := StandardGaussian.radialProbability d)
        (fun u : Polar.UnitSphere d => (f u) ^ 2) (fun r : ℝ => r ^ 2),
        StandardGaussian.radial_second_moment hd u₀, mul_comm]

end HotSpots.SphereAnalysis
