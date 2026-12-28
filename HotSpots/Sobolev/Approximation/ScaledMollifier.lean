import HotSpots.Sobolev.Approximation.LipschitzMollification
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The actual dilation of a smooth unit-mass kernel, including its Jacobian. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.LipschitzAnalysis

variable {d : ℕ}

def scaledKernel (ρ : Space d → ℝ) (δ : ℝ) : Space d → ℝ :=
  fun x => (δ ^ d)⁻¹ * ρ (δ⁻¹ • x)

theorem scaledKernel_contDiff {ρ : Space d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (δ : ℝ) :
    ContDiff ℝ ∞ (scaledKernel ρ δ) := by
  have hlin : ContDiff ℝ ∞ (fun x : Space d => δ⁻¹ • x) := by fun_prop
  exact contDiff_const.mul (hρ.comp hlin)

theorem scaledKernel_support {ρ : Space d → ℝ}
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) 1) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (scaledKernel ρ δ) ⊆ closedBall (0 : Space d) δ := by
  intro x hx
  have hx' : x ∈ tsupport (fun y : Space d => ρ (δ⁻¹ • y)) :=
    tsupport_mul_subset_right (f := fun _ : Space d => (δ ^ d)⁻¹)
      (g := fun y : Space d => ρ (δ⁻¹ • y)) hx
  have hlin : Continuous (fun y : Space d => δ⁻¹ • y) := by fun_prop
  have hx'' := tsupport_comp_subset_preimage ρ hlin hx'
  have hb := hs hx''
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ)] at hb
  rw [mem_closedBall, dist_zero_right]
  have hh : ‖x‖ / δ ≤ 1 := by simpa only [div_eq_inv_mul] using hb
  simpa using (div_le_iff₀ hδ).mp hh

theorem scaledKernel_compactSupport {ρ : Space d → ℝ}
    (hs : tsupport ρ ⊆ closedBall (0 : Space d) 1) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (scaledKernel ρ δ) :=
  (isCompact_closedBall (0 : Space d) δ).of_isClosed_subset isClosed_closure
    (scaledKernel_support hs hδ)

theorem scaledKernel_integral (k : Mollification.ProbabilityKernel d) {δ : ℝ}
    (hδ : 0 < δ) : (∫ x, scaledKernel k δ x) = 1 := by
  unfold scaledKernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume k hδ.le,
    k.integral_one]
  simp only [Space, finrank_euclideanSpace_fin, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')

def scaledProbabilityKernel (k : Mollification.ProbabilityKernel d)
    (hk : ContDiff ℝ ∞ k) (hs : tsupport k ⊆ closedBall (0 : Space d) 1)
    {δ : ℝ} (hδ : 0 < δ) : Mollification.ProbabilityKernel d where
  toFun := scaledKernel k δ
  nonneg _x := mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le _)) (k.nonneg _)
  integrable := (scaledKernel_contDiff hk δ).continuous.integrable_of_hasCompactSupport
    (scaledKernel_compactSupport hs hδ)
  integral_one := scaledKernel_integral k hδ

end HotSpots.LipschitzAnalysis
