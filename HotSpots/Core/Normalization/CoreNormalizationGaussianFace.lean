import HotSpots.Core.Normalization.CoreNormalizationFaceBound
import HotSpots.Core.Normalization.CoreNormalizationGaussianMean
import HotSpots.Core.Normalization.ProductGaussianBallTail

/-! The Gaussian mean of the actual end-face values converges uniformly to one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder CoreCold CoreParameter

theorem gaussian_face_uniform_convergence {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
      ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1,
        |(∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y * u.value (point n (4, y))) - 1| < ε := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  have hneg0 := hneg (1 / 2) (by norm_num)
  obtain ⟨r, hr, hr0, hnorm⟩ := exists_normalization_error hsmooth hcompact hβ hneg0 hb hD hconv
  obtain ⟨s, hs, hmean⟩ := exists_gaussian_profile_error hsmooth hcompact hβ hneg hb hD hconv
  obtain ⟨ε₀, P, hε₀, hP0, hP⟩ := CoreMixed.profile_uniform_lipschitz
  let L : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  let H : ℝ := P + L
  have hH : 0 ≤ H := add_nonneg P.coe_nonneg L.coe_nonneg
  intro ε hε
  let η := min 1 (ε / (4 * (H + 1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη4 : η ≤ 4 := (min_le_left _ _).trans (by norm_num)
  have hηsmall : H * η < ε / 2 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (H + 1) by positivity)).mp (min_le_right 1 (ε / (4 * (H + 1))))
    change η * (4 * (H + 1)) ≤ ε at hh
    nlinarith only [hh, hη, hH, hε]
  have htail := CoreMass.exponential_tendsto 2 (GaussianStatistics.concentrationRate_pos 0 (by norm_num : (0 : ℝ) < 1))
  have hsmall : Tendsto (fun n : ℕ => 2 * Real.exp (-GaussianStatistics.concentrationRate 0 1 * n) +
      (s n + 2 * r n) / ((Real.exp (-24) / 4) * η)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_div] using htail.add ((hs.add (hr.const_mul 2)).div_const _)
  filter_upwards [hnorm, hmean, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg0 hb hD hconv,
    (tendsto_const_div_atTop_nhds_zero_nat D).eventually (eventually_lt_nhds hε₀),
    (tendsto_const_div_atTop_nhds_zero_nat D).eventually (eventually_lt_nhds zero_lt_one),
    hsmall.eventually (eventually_lt_nhds (half_pos hε))] with n hnorm hmean hU hεP hε1 hsmall
  intro hn u v hv
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have hface := gaussian_face_deficit_le hD.le hψ hb β hn u (hr0 n) hη hη4
    ⟨div_nonneg hD.le (Nat.cast_nonneg _), hε1.le⟩ (hnorm hn u).2 (hU hn u).2.1
    (hP (D / n) ⟨div_nonneg hD.le (Nat.cast_nonneg _), hεP.le⟩) (hnorm hn u).1 hv0 (hmean hn u v hv)
  have htailn := ProductGaussian.ou_ball_mass_error hn hv
  have hq := (gaussian_face_mean_bounds hD.le hψ hb β hn u hv0).2
  rw [abs_of_nonpos (sub_nonpos.mpr hq), neg_sub]
  change 1 - _ < ε
  change _ < ε / 2 at hsmall
  change H * η < ε / 2 at hηsmall
  change 1 - _ ≤ _ + _ + H * η at hface
  linarith only [hface, htailn, hsmall, hηsmall]

end HotSpots.CoreNormalization
