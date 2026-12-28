import HotSpots.Core.Normalization.CoreNormalizationGaussianRemainder
import HotSpots.Core.Normalization.CoreNormalizationGaussianError
import HotSpots.Core.Normalization.CoreNormalizationConvergence
import HotSpots.Core.Normalization.GaussianCylinderMass

/-! The profile deficit has a uniformly vanishing Gaussian cylinder mean. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold CoreParameter GaussianPairing

theorem exists_gaussian_profile_error {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
        ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1,
          inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
            (coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u • profileL2 D hn -
              scalarMap (referenceWeight D hn) (referencePair hD.le (hsmooth.of_le (by simp)) hb β hn u).val) ≤ r n := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  have hneg0 := hneg (1 / 2) (by norm_num)
  let L : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  let δ := fun n => CoreMixed.coreValue hD.le hψ hb β n - CoreMixed.baselineSequence D n
  obtain ⟨Cδ, cδ, hCδ, hcδ, hδ⟩ := (CoreMixed.core_asymptotics hD.le hψ hb β hcompact hβ hneg0).1
  obtain ⟨Cm, cm, hCm, hcm, hm⟩ := fiberError_mean_exponential hsmooth hcompact hβ hneg0 hb hD hconv
  obtain ⟨ε₀, S, hε₀, hS, hsurv⟩ := IntervalPerturbation.uniform_survival_pointwise IntervalBaseline.length_pos (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨rD, hrD, hDuh⟩ := exists_gaussian_duhamel_error hsmooth hcompact hβ hneg hb hD hconv
  refine ⟨fun n => S * Real.exp (δ n * heatTime n) * mixingRate 0 L Cm cm n + rD n, ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using
      (((reactionFactor_tendsto hcδ hδ).const_mul S).mul (mixingRate_tendsto 0 L Cm hcm)).add hrD
  filter_upwards [hδ, hm, hDuh, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg0 hb hD hconv,
    (tendsto_const_div_atTop_nhds_zero_nat D).eventually (eventually_lt_nhds hε₀),
    heatTime_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with n hδ hm hDu hU hε ht
  intro hn u v hv
  have hh := gaussian_profile_remainder_le hD.le hψ hb β hn u (hU hn u).2.1
    (zero_lt_one.trans_le ht) (mul_nonneg hδ.1 (zero_le_one.trans ht))
    (fun x hx => hsurv (D / n) ⟨div_nonneg hD.le (Nat.cast_nonneg _), hε.le⟩ (heatTime n) ht x hx)
    (lt_of_lt_of_le (by norm_num) hv.1) (hDu hn u v hv)
  apply hh.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hS.le (Real.exp_pos _).le)
  simpa only [mixingRate, zero_div, mul_zero, zero_mul, add_zero] using
    add_le_add (hm hn u) (le_refl (4 * (L : ℝ) * Real.sqrt n * Real.exp (-2 * heatTime n)))

end HotSpots.CoreNormalization
