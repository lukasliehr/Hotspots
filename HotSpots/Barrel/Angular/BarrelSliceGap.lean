import HotSpots.Barrel.Angular.BarrelSphereSlice

/-! The exact angular gap on a physical-radius slice, allowing any constant
base component and any constant radial coefficient to be subtracted. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Barrel

theorem fiberSlice_gap {k p : ℕ} (hp : 2 ≤ p) {f : Space (k + p) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : Space k) (r : ℝ) (a : Space k) (b : ℝ) :
    ((p : ℝ) - 1) * (∫ θ : Polar.UnitSphere p,
      (fiberSlice f x r θ - ∫ η : Polar.UnitSphere p, fiberSlice f x r η ∂Polar.sphereProbability p) ^ 2
        ∂Polar.sphereProbability p) ≤
      r ^ 2 * ∫ θ : Polar.UnitSphere p,
        ‖gradient f (slicePoint x r θ) - (coordinates k p).symm (a, b • (θ : Space p))‖ ^ 2
          ∂Polar.sphereProbability p := by
  have hp₀ : 0 < p := by omega
  have hpr : 0 < (p : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  let : IsProbabilityMeasure (Polar.sphereProbability p) := Polar.sphereProbability_isProbability hp₀
  have hs := fiberSlice_contDiff hf x r
  obtain ⟨C, hC⟩ := SphereAnalysis.sphere_lipschitz_of_contDiff hs
  have hmem := SphereAnalysis.sphere_function_memLp_two hp₀ hC
  have hgap := SphereAnalysis.poincare_contDiff hp hs
  rw [ProbabilityVariance.variance_eq_centered hmem, ← div_eq_inv_mul] at hgap
  have hgap' := (le_div_iff₀ hpr).mp hgap
  have ht := SphereAnalysis.sphere_energy_integrable hp₀ hC (fun θ => hs.differentiable one_ne_zero θ)
  have hG := continuous_gradient hf
  have hcontinuous : Continuous (fun θ : Polar.UnitSphere p =>
      ‖gradient f (slicePoint x r θ) - (coordinates k p).symm (a, b • (θ : Space p))‖ ^ 2) := by
    unfold slicePoint
    fun_prop
  have hi := hcontinuous.integrable_of_hasCompactSupport (μ := Polar.sphereProbability p)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ θ, ‖SphereAnalysis.tangentialGradient (fiberSlice f x r) θ‖ ^ 2 ∂Polar.sphereProbability p := by
      simpa only [mul_comm] using hgap'
    _ ≤ ∫ θ : Polar.UnitSphere p, r ^ 2 *
        ‖gradient f (slicePoint x r θ) - (coordinates k p).symm (a, b • (θ : Space p))‖ ^ 2
          ∂Polar.sphereProbability p := by
      apply integral_mono ht (hi.const_mul _)
      exact fun θ => fiberSlice_tangential_bound (hf.differentiable one_ne_zero) x r θ a b
    _ = _ := integral_const_mul _ _

end HotSpots.Barrel
