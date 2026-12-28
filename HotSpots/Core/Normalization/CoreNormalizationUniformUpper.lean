import HotSpots.Core.Normalization.CoreNormalizationHeatBounds
import HotSpots.Core.Normalization.CoreNormalizationRate

/-! The maximum normalization forces the ground coefficient to one and a uniform upper profile bound. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology NNReal ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold CoreParameter

private theorem uniform_heat_algebra {u c e p S E R : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (he : 1 ≤ e) (hp : p ∈ Icc 0 1)
    (hS : 0 ≤ S) (hER : E ≤ R) (hu : u ≤ c * e * p + S * e * E) :
    u ≤ c * p + (2 * (e - 1) + S * e * R) := by
  have hcp : c * p ≤ 2 := (mul_le_mul_of_nonneg_left hp.2 hc0).trans (by simpa using hc2)
  have h₁ := mul_le_mul_of_nonneg_right hcp (sub_nonneg.mpr he)
  have h₂ := mul_le_mul_of_nonneg_left hER (mul_nonneg hS (zero_le_one.trans he))
  nlinarith [h₁, h₂]

theorem exists_uniform_heat_error {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
        ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
          1 - coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u ≤ r n ∧
          ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
            u.value z ≤ coefficient hD.le (hsmooth.of_le (by simp)) hb β hn u *
              CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r n := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  let K := K₁ ψ β GaussianStatistics.baselineExcess b
  let L : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  let δ := fun n => CoreMixed.coreValue hD.le hψ hb β n - CoreMixed.baselineSequence D n
  obtain ⟨Cδ, cδ, hCδ, hcδ, hδ⟩ := (CoreMixed.core_asymptotics hD.le hψ hb β hcompact hβ hneg).1
  obtain ⟨Cm, cm, hCm, hcm, hm⟩ := fiberError_mean_exponential hsmooth hcompact hβ hneg hb hD hconv
  obtain ⟨ε₀, S, hε₀, hS, hsurv⟩ := IntervalPerturbation.uniform_survival_pointwise IntervalBaseline.length_pos (by norm_num : (0 : ℝ) ≤ 2)
  let r := heatError δ K L Cm cm S
  refine ⟨r, heatError_tendsto hcδ hcm hδ K L Cm S, ?_⟩
  filter_upwards [hδ, hm, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv,
    fiberError_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv,
    (tendsto_const_div_atTop_nhds_zero_nat D).eventually (eventually_lt_nhds hε₀),
    heatTime_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with n hδ hm hU hc hε ht
  intro hn u
  have ht0 : 0 < heatTime n := zero_lt_one.trans_le ht
  have hK0 : 0 ≤ K / Real.sqrt n := div_nonneg (K₁_nonnegative ψ β GaussianStatistics.baselineExcess hb) (Real.sqrt_nonneg _)
  have hK : ∀ y ∈ GaussianBall.ouDomain n, ‖gradient (CoreMixed.parameterFamily ψ β b n) y‖ ≤ K / Real.sqrt n := by
    intro y hy
    apply (cutoff_bounds hsmooth hcompact β GaussianStatistics.baselineExcess hb n hn).2.2.1 y
    have hy' : ‖y‖ < 2 * Real.sqrt n := mem_ball_zero_iff.mp hy
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hbnd := value_heat_bound hD.le hψ hb β hn u (hU hn u).2.1 hK0 hK ht0
    (fun x hx => hsurv (D / n) ⟨div_nonneg hD.le (Nat.cast_nonneg _), hε.le⟩ (heatTime n) ht x hx)
  have hscale : 1 ≤ Real.exp (δ n * heatTime n) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hδ.1 ht0.le)
  have hu : ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      u.value z ≤ coefficient hD.le hψ hb β hn u *
        CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r n := by
    intro z hz
    apply uniform_heat_algebra (hc hn u).1.1 (hc hn u).1.2 hscale
      (CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) (closure_axial_mem hz)) hS.le _ (hbnd z hz)
    exact add_le_add (add_le_add (hm hn u) le_rfl) le_rfl
  refine ⟨?_, hu⟩
  obtain ⟨z, hz, he⟩ := DomainBasics.maxOn_attained (domain_bounded isBounded_ball).isCompact_closure
    ((domain_nonempty IntervalBaseline.length_pos (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))).mono subset_closure) u.continuous
  rw [u.maximum] at he
  have hh := hu z hz
  have hp := (CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) (closure_axial_mem hz)).2
  have hcp := mul_le_mul_of_nonneg_left hp (coefficient_nonneg hD.le hψ hb β hn u)
  rw [he] at hh
  nlinarith [hcp]

end HotSpots.CoreNormalization
