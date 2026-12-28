import HotSpots.Core.TransverseHeat.CoreTransverseData
import HotSpots.Core.TransverseHeat.OrdinaryBallGaussianBridge

/-! The actual ordinary transverse heat at the center tends to one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreTransverse
open Cylinder WeightedSobolev CoreCold CoreParameter OrdinaryBallHeat

local instance interior_heat_compact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance interior_heat_finite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

theorem interior_heat_lower {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : ∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, ψ r ∂gaussianReal 0 v) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    {T : ℝ} (hT : 1 / 4 < T) (hT1 : T < 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        1 - ε < heat hn (GaussianBall.radius_pos hn) T.toNNReal
          (face hD.le (hsmooth.of_le (by simp)) hb β hn u) ⟨0, subset_closure (mem_ball_self (GaussianBall.radius_pos hn))⟩ := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  have hT0 : 0 < T := (by norm_num : (0 : ℝ) < 1 / 4).trans hT
  have hv : (2 * T).toNNReal ∈ Icc (1 / 2 : ℝ≥0) 1 := by
    constructor <;> apply NNReal.coe_le_coe.mp <;> rw [Real.coe_toNNReal _ (by positivity)] <;> norm_num <;> linarith
  let c := 1 / (2 * T) - Real.log 2 / 2
  have hc : 0 < c := by
    have hdiv : 1 ≤ 1 / (2 * T) := (le_div_iff₀ (by positivity : 0 < 2 * T)).mpr (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    dsimp only [c]
    linarith only [hdiv, hlog]
  intro ε hε
  have hface := (CoreNormalization.normalization hsmooth hcompact hβ hneg hb hD hconv).2 (ε / 2) (half_pos hε)
  have htail : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * c)) atTop (𝓝 0) := by
    simpa only [one_mul, neg_mul, mul_neg, mul_comm] using CoreMass.exponential_tendsto 1 hc
  filter_upwards [hface, htail.eventually (eventually_lt_nhds (half_pos hε))] with n hface htail
  intro hn u
  have hh := gaussian_lower_continuous hn (GaussianBall.radius_pos hn) (gaussianBall_radius_squared n)
    (face hD.le hψ hb β hn u) (face_bounds hD.le hψ hb β hn u) hT0
  have he : (∫ y in ball (0 : Space n) (2 * Real.sqrt n),
      closureExtend (face hD.le hψ hb β hn u) y ∂ProductGaussian.probability n (2 * T).toNNReal) =
      ∫ y in ball (0 : Space n) (2 * Real.sqrt n), u.value (point n (4, y))
        ∂ProductGaussian.probability n (2 * T).toNNReal := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [closureExtend_apply _ (subset_closure hy)]
    rfl
  dsimp only [GaussianBall.radius] at hh
  rw [he] at hh
  have hlow := (abs_lt.mp (hface hn u (2 * T).toNNReal hv)).1
  change Real.exp (-(n : ℝ) * c) < ε / 2 at htail
  change _ - Real.exp (-(n : ℝ) * c) ≤ _ at hh
  apply lt_of_lt_of_le _ hh
  linarith only [hlow, htail]

end HotSpots.CoreTransverse
