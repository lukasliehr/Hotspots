import HotSpots.Foundations.GaussianHomogeneousEnergy

/-! The exact spherical variance bound, obtained from the actual Gaussian
inequality and the homogeneous extension, without spherical spectral theory. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SphereAnalysis

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem poincare_mean_zero (hd : 2 ≤ d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1))
    (hf : ∀ u : Polar.UnitSphere d, DifferentiableAt ℝ f (u : Space d))
    (hz : (∫ u : Polar.UnitSphere d, f u ∂Polar.sphereProbability d) = 0) :
    (∫ u : Polar.UnitSphere d, (f u) ^ 2 ∂Polar.sphereProbability d) ≤
      ((d : ℝ) - 1)⁻¹ * ∫ u, ‖tangentialGradient f u‖ ^ 2 ∂Polar.sphereProbability d := by
  have hd₀ : 0 < d := by omega
  obtain ⟨C, hC⟩ := homogeneous_lipschitz hL
  have hi := StandardGaussian.poincare_lipschitz hC
  rw [ProbabilityVariance.variance, homogeneous_second_moment hd₀ hL,
    homogeneous_integral hd₀ hL, hz, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    homogeneous_energy hd₀ hL hf] at hi
  have hdr : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 1)).mpr
  nlinarith

theorem poincare (hd : 2 ≤ d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1))
    (hf : ∀ u : Polar.UnitSphere d, DifferentiableAt ℝ f (u : Space d)) :
    ProbabilityVariance.variance (Polar.sphereProbability d) (fun u : Polar.UnitSphere d => f u) ≤
      ((d : ℝ) - 1)⁻¹ * ∫ u, ‖tangentialGradient f u‖ ^ 2 ∂Polar.sphereProbability d := by
  have hd₀ : 0 < d := by omega
  let : IsProbabilityMeasure (Polar.sphereProbability d) := Polar.sphereProbability_isProbability hd₀
  let m := ∫ u : Polar.UnitSphere d, f u ∂Polar.sphereProbability d
  let g : Space d → ℝ := fun x => f x - m
  have hgL : LipschitzOnWith L g (sphere (0 : Space d) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      dist (g x) (g y) = dist (f x) (f y) := by
        simp only [dist_eq_norm]
        congr 1
        dsimp [g]
        ring
      _ ≤ _ := hL.dist_le_mul x hx y hy
  have hgd (u : Polar.UnitSphere d) : DifferentiableAt ℝ g (u : Space d) := (hf u).sub_const m
  have hgz : (∫ u : Polar.UnitSphere d, g u ∂Polar.sphereProbability d) = 0 :=
    ProbabilityVariance.integral_center (sphere_function_memLp_two hd₀ hL)
  have hgrad : gradient g = gradient f := by
    funext x
    simp only [gradient, g, fderiv_sub_const]
  have htg : tangentialGradient g = tangentialGradient f := by
    funext u
    unfold tangentialGradient
    rw [hgrad]
  have hi := poincare_mean_zero hd hgL hgd hgz
  rw [htg] at hi
  rw [ProbabilityVariance.variance_eq_centered (sphere_function_memLp_two hd₀ hL)]
  exact hi

theorem sphere_lipschitz_of_contDiff (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ≥0, LipschitzOnWith C f (sphere (0 : Space d) 1) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space d) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hh : LipschitzOnWith C f (closedBall (0 : Space d) 1) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hf.differentiable one_ne_zero x)
      (fun x hx => by exact_mod_cast (hM x hx).trans (le_max_left M 0)) (convex_closedBall _ _)
  exact ⟨C, hh.mono sphere_subset_closedBall⟩

theorem poincare_contDiff (hd : 2 ≤ d) (hf : ContDiff ℝ 1 f) :
    ProbabilityVariance.variance (Polar.sphereProbability d) (fun u : Polar.UnitSphere d => f u) ≤
      ((d : ℝ) - 1)⁻¹ * ∫ u, ‖tangentialGradient f u‖ ^ 2 ∂Polar.sphereProbability d := by
  obtain ⟨C, hC⟩ := sphere_lipschitz_of_contDiff hf
  exact poincare hd hC (fun u => hf.differentiable one_ne_zero u)

theorem poincare_on_neighborhood (hd : 2 ≤ d) {O : Set (Space d)} (ho : IsOpen O)
    (hO : sphere (0 : Space d) 1 ⊆ O) (hf : ContDiffOn ℝ 1 f O)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1)) :
    ProbabilityVariance.variance (Polar.sphereProbability d) (fun u : Polar.UnitSphere d => f u) ≤
      ((d : ℝ) - 1)⁻¹ * ∫ u, ‖tangentialGradient f u‖ ^ 2 ∂Polar.sphereProbability d := by
  apply poincare hd hL
  intro u
  exact (hf.differentiableOn one_ne_zero u (hO u.2)).differentiableAt (ho.mem_nhds (hO u.2))

end HotSpots.SphereAnalysis
