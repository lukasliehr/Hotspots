import HotSpots.Core.Normalization.CoreNormalizationResidual

/-! The actual reference residual is uniformly bounded and supported on the rare cutoff region. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

theorem residual_zero {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {z : Space (n + 1)} (hz : CoreMixed.parameterFamily ψ β b n (transverse n z) = 2) :
    residual hD hψ hb β hn u z = 0 := by
  have ha := CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b (n := n)
  have hh := CoreProduct.logarithmicRatio_gradient_zero
    (ha.differentiable (by simp)).differentiableAt
    (fun y => (CoreMixed.parameterFamily_range ψ β hb n y).1) hz
  exact (congrArg (fun v => inner ℝ
    (gradientMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val z) v) hh).trans (inner_zero_right _)

theorem logarithmic_gradient_bound {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n) {z : Space (n + 1)}
    (hz : z ∈ domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) :
    ‖gradient (CoreProduct.logarithmicRatio (CoreMixed.parameterFamily ψ β b n)) z‖ ≤
      b - 2 + 4 * K₁ ψ β GaussianStatistics.baselineExcess b := by
  have hc := cutoff_bounds hsmooth hcompact β GaussianStatistics.baselineExcess hb n hn
  have hK := K₁_nonnegative ψ β GaussianStatistics.baselineExcess hb
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hn
  have hy : ‖transverse n z‖ ≤ 3 * Real.sqrt n := by
    have hh : ‖transverse n z‖ < 2 * Real.sqrt n := mem_ball_zero_iff.mp hz.2
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hg : ‖gradient (CoreMixed.parameterFamily ψ β b n) (transverse n z)‖ ≤
      K₁ ψ β GaussianStatistics.baselineExcess b :=
    (hc.2.2.1 _ hy).trans (div_le_self hK hs)
  exact CoreProduct.logarithmicRatio_gradient_bound
    (hc.1.1.differentiable (by simp)).differentiableAt ⟨hz.1.1.le, hz.1.2.le⟩ (hc.2.1 _) hg

theorem residual_eventual_bound {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        ∀ᵐ z ∂(referenceWeight D hn).measure,
          ‖residual hD.le (hsmooth.of_le (by simp)) hb β hn u z‖ ≤
            Real.exp 1 * (b - 2 + 4 * K₁ ψ β GaussianStatistics.baselineExcess b) := by
  filter_upwards [normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv] with n hbounds
  intro hn u
  let W := coreWeight hD.le (hsmooth.of_le (by simp)) hb β n
  let V := referenceWeight D hn
  have hg := V.ae_iff.mpr (W.ae_iff.mp (hbounds hn u).2.2)
  filter_upwards [hg, changeWeight_gradient_ae W V u.pair.val,
    V.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hg he hz
  have hgv : ‖gradientMap V (referencePair hD.le (hsmooth.of_le (by simp)) hb β hn u).val z‖ ≤ Real.exp 1 := by
    exact (congrArg norm he).trans_le hg
  change ‖inner ℝ _ _‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hgv (logarithmic_gradient_bound hsmooth hcompact β hb hn hz)
      (norm_nonneg _) (Real.exp_pos 1).le)

end HotSpots.CoreNormalization
