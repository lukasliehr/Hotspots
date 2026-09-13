import HotSpots.Foundations.AnalyticColdBound
import HotSpots.Foundations.CylinderMixedNormalizedGround
import HotSpots.Foundations.CylinderMixedEqualMeasure
import HotSpots.Foundations.CoreParityWeights
import HotSpots.Foundations.WeightRelativeDensity

/-! Existence of the normalized actual core used by the cold theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev CoreParameter

theorem normalizedCore_exists {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    {n : ℕ} (hn : 0 < n) (hN : 5 * K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ)) :
    Nonempty (NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  let W := coreWeight hD.le hψ hb β n
  let WF := CoreParity.fullWeight hD hψ hb β n
  let V := positiveWeight IntervalBaseline.length_pos WF
  have hdata := CorePotential.core_contract hsmooth hcompact β GaussianStatistics.baselineExcess hb hn hconv hN
  have hsub : CorePotential.core n ⊆ CorePotential.neighborhood n :=
    fun z hz => hdata.2.2.1 (subset_closure hz)
  obtain ⟨L, hLip⟩ := hdata.2.2.2.2.1
  have hL : LipschitzOnWith L (CorePotential.potential ψ β GaussianStatistics.baselineExcess b D)
      (CorePotential.core n) := hLip.mono hsub
  have hC : ConvexOn ℝ (CorePotential.core n)
      (CorePotential.potential ψ β GaussianStatistics.baselineExcess b D) :=
    hdata.2.2.2.1.subset hsub (slab_convex (convex_ball _ _))
  have hW : ∀ᵐ z ∂volume.restrict (CorePotential.core n),
      (WF.density z : ℝ) = Real.exp (-CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z) :=
    Filter.Eventually.of_forall (CoreParity.fullWeight_density hD hψ hb β n)
  obtain ⟨u, f, hu, hfc, hrep, hmax, _⟩ := continuous_normalized_mixed_ground
    IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) WF
    (CoreParity.fullWeight_symmetry hD hψ hb β n) hL hC hW
  have hV : (fun z => (V.density z : ℝ)) =ᵐ[
      volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))]
      ConditionalKernel.jointDensity (D / n) (parameter ψ β GaussianStatistics.baselineExcess b) :=
    ConditionalKernel.fullWeight_positive_density IntervalBaseline.length_pos
      (div_nonneg hD.le (Nat.cast_nonneg n)) isOpen_ball (CoreMixed.parameterFamily ψ β b n)
      (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous.continuousOn
      (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y)
      (fun y hy => (mem_ball_zero_iff.mp hy).le)
  have hdensity : (fun z => (V.density z : ℝ)) =ᵐ[
      volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))] fun z => (W.density z : ℝ) :=
    hV.trans (coreWeight_density hD.le hψ hb β n).symm
  have hmeasure : V.measure = W.measure := V.measure_eq_of_real_density W hdensity
  let T := changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) V W
  have hweak := changeMixedWeight_weak_eigen IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) V W hmeasure u hu
  have heValue : mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) V 0 = CoreMixed.coreValue hD.le hψ hb β n := by
    rw [coreValue_eq_mixed hD.le hψ hb β hn]
    exact mixedValue_eq_of_density IntervalBaseline.length_pos isOpen_ball isBounded_ball
      (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) V W hdensity 0
  have hrepr : scalarMap W (T u).val =ᵐ[W.measure] f :=
    (changeWeight_scalar_ae V W u.val).trans (W.ae_iff.mpr (V.ae_iff.mp hrep))
  refine ⟨⟨T u, f, ?_, hfc, hrepr, hmax⟩⟩
  intro v
  exact (hweak v).trans (congrArg (fun r : ℝ => r *
    inner ℝ (scalarMap W (T u).val) (scalarMap W v.val)) heValue)

theorem normalizedCore_eventually_exists {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      Nonempty (NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (5 * K₂ ψ β GaussianStatistics.baselineExcess b))] with n hN
  exact fun hn => normalizedCore_exists hsmooth hcompact β hb hD hconv hn hN

end HotSpots.CoreCold
