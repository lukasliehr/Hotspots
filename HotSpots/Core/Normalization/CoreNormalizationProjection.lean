import HotSpots.Core.Normalization.CoreNormalizationEnergy
import HotSpots.Core.Normalization.CoreProductGap

/-! Exponential concentration at the actual reference product ground state. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

def projection {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    ScalarL2 (referenceWeight D hn) :=
  Spectral.groundProjection (mixedSpectrum IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn)).basis
    (scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val)

theorem projection_error_exponential {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        ‖scalarMap (referenceWeight D hn) (referencePair hD.le (hsmooth.of_le (by simp)) hb β hn u).val -
          projection hD.le (hsmooth.of_le (by simp)) hb β hn u‖ ^ 2 ≤ C * Real.exp (-c * n) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨C, c, hC, hc, henergy⟩ := energyDefect_exponential hsmooth hcompact hβ hneg hb hD hconv
  obtain ⟨ε₀, γ, hε₀, hγ, hgap⟩ := CoreProduct.uniform_gap IntervalBaseline.length_pos
  refine ⟨C / γ, c, div_pos hC hγ, hc, ?_⟩
  filter_upwards [henergy, (tendsto_const_div_atTop_nhds_zero_nat D).eventually
    (eventually_lt_nhds hε₀)] with n hE hε
  intro hn u
  have hε' : D / n ∈ Icc 0 ε₀ := ⟨div_nonneg hD.le (Nat.cast_nonneg n), hε.le⟩
  have hdata := hgap (D / n) hε' n hn
  have hh := CoreProduct.projection_energy_bound IntervalBaseline.length_pos (D / n) hn hdata.1 hdata.2
    (referencePair hD.le hψ hb β hn u)
  change γ * ‖scalarMap (referenceWeight D hn) (referencePair hD.le hψ hb β hn u).val -
      projection hD.le hψ hb β hn u‖ ^ 2 ≤ energyDefect hD.le hψ hb β hn u at hh
  have hle := hh.trans (hE hn u)
  calc
    _ ≤ (C * Real.exp (-c * n)) / γ := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hle)
    _ = _ := by ring

end HotSpots.CoreNormalization
