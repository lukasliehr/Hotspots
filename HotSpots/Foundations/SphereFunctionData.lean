import HotSpots.Foundations.HomogeneousLipschitz
import HotSpots.Foundations.GaussianPoincareLipschitz

/-! Measurability and finite angular energy from actual sphere data. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SphereAnalysis

variable {d : ℕ} {f : Space d → ℝ} {L C : ℝ≥0}

theorem sphere_function_continuous (hL : LipschitzOnWith L f (sphere (0 : Space d) 1)) :
    Continuous (fun u : Polar.UnitSphere d => f u) := hL.continuousOn.domRestrict

theorem sphere_function_memLp_two (hd : 0 < d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1)) :
    MemLp (fun u : Polar.UnitSphere d => f u) 2 (Polar.sphereProbability d) := by
  let : IsProbabilityMeasure (Polar.sphereProbability d) := Polar.sphereProbability_isProbability hd
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn hL.continuousOn
  exact MemLp.of_bound (sphere_function_continuous hL).aestronglyMeasurable M
    (Eventually.of_forall fun u => hM u u.2)

theorem tangentialGradient_measurable (f : Space d → ℝ) : Measurable (tangentialGradient f) := by
  have hg : Measurable (fun u : Polar.UnitSphere d => gradient f u) :=
    (LipschitzAnalysis.measurable_gradient f).comp measurable_subtype_coe
  change Measurable (fun u : Polar.UnitSphere d =>
    gradient f u - inner ℝ (u : Space d) (gradient f u) • (u : Space d))
  have hi : Measurable (fun u : Polar.UnitSphere d => inner ℝ (u : Space d) (gradient f u)) :=
    measurable_subtype_coe.inner hg
  exact hg.sub (hi.smul measurable_subtype_coe)

theorem norm_tangentialGradient_le (hC : LipschitzWith C (homogeneous f)) (u : Polar.UnitSphere d)
    (hf : DifferentiableAt ℝ f (u : Space d)) : ‖tangentialGradient f u‖ ≤ (C : ℝ) := by
  have he := homogeneous_gradient_norm_sq zero_lt_one u hf
  simp only [one_smul] at he
  have hb := LipschitzAnalysis.norm_gradient_le hC (u : Space d)
  nlinarith [sq_nonneg (f u), norm_nonneg (tangentialGradient f u),
    norm_nonneg (gradient (homogeneous f) u), C.coe_nonneg]

theorem sphere_tangential_memLp_two (hd : 0 < d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1))
    (hf : ∀ u : Polar.UnitSphere d, DifferentiableAt ℝ f (u : Space d)) :
    MemLp (tangentialGradient f) 2 (Polar.sphereProbability d) := by
  let : IsProbabilityMeasure (Polar.sphereProbability d) := Polar.sphereProbability_isProbability hd
  obtain ⟨C, hC⟩ := homogeneous_lipschitz hL
  exact MemLp.of_bound (tangentialGradient_measurable f).aestronglyMeasurable (C : ℝ)
    (Eventually.of_forall fun u => norm_tangentialGradient_le hC u (hf u))

theorem sphere_energy_integrable (hd : 0 < d)
    (hL : LipschitzOnWith L f (sphere (0 : Space d) 1))
    (hf : ∀ u : Polar.UnitSphere d, DifferentiableAt ℝ f (u : Space d)) :
    Integrable (fun u => ‖tangentialGradient f u‖ ^ 2) (Polar.sphereProbability d) :=
  (sphere_tangential_memLp_two hd hL hf).norm.integrable_sq

end HotSpots.SphereAnalysis
