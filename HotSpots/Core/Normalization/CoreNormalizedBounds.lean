import HotSpots.Core.ColdBound.CoreColdExistence
import HotSpots.Core.Normalization.CylinderMixedEigenLipschitz

/-! Positivity and dimension-independent regularity of every normalized core. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev CoreParameter

theorem normalizedCore_bounds {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D)
    (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n)
    (u : NormalizedCore hD hψ hb β hn) :
    ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      0 ≤ u.value z ∧ u.value z ≤ 1 := by
  apply normalized_ground_bounds IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))
    (coreWeight hD hψ hb β n) u.pair _ u.continuous u.representative u.maximum
  intro v
  rw [← coreValue_eq_mixed hD hψ hb β hn]
  exact u.eigen v

theorem full_positive_measure {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 < D)
    (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ) (n : ℕ) :
    (positiveWeight IntervalBaseline.length_pos (CoreParity.fullWeight hD hψ hb β n)).measure =
      (coreWeight hD.le hψ hb β n).measure := by
  let V := positiveWeight IntervalBaseline.length_pos (CoreParity.fullWeight hD hψ hb β n)
  have hV : (fun z => (V.density z : ℝ)) =ᵐ[
      volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))]
      ConditionalKernel.jointDensity (D / n) (parameter ψ β GaussianStatistics.baselineExcess b) :=
    ConditionalKernel.fullWeight_positive_density IntervalBaseline.length_pos
      (div_nonneg hD.le (Nat.cast_nonneg n)) isOpen_ball (CoreMixed.parameterFamily ψ β b n)
      (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous.continuousOn
      (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y)
      (fun y hy => (mem_ball_zero_iff.mp hy).le)
  exact V.measure_eq_of_real_density _ (hV.trans (coreWeight_density hD.le hψ hb β n).symm)

theorem normalizedCore_lipschitz {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    {n : ℕ} (hn : 0 < n) (hN : 5 * K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ))
    (hev : CoreMixed.coreValue hD.le (hsmooth.of_le (by simp)) hb β n ≤ 2)
    (u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn) :
    LipschitzOnWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩ u.value
      (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  let W := coreWeight hD.le hψ hb β n
  let WF := CoreParity.fullWeight hD hψ hb β n
  let V := positiveWeight IntervalBaseline.length_pos WF
  have hnB : (ball (0 : Space n) (2 * Real.sqrt n)).Nonempty :=
    nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)
  let v := changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) hnB W V u.pair
  have hmeasure : W.measure = V.measure := (full_positive_measure hD hψ hb β n).symm
  have hweak := changeMixedWeight_weak_eigen IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) hnB W V hmeasure u.pair u.eigen
  have hrep : scalarMap V v.val =ᵐ[V.measure] u.value :=
    (changeWeight_scalar_ae W V u.pair.val).trans (V.ae_iff.mpr (W.ae_iff.mp u.representative))
  have heig := weak_eigen_of_max_one IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) hnB V v hweak u.continuous hrep u.maximum
  have hub := normalizedCore_bounds hD.le hψ hb β hn u
  have hvb : ∀ᵐ z ∂V.measure, ‖scalarMap V v.val z‖ ≤ 1 := by
    filter_upwards [hrep, V.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hz hzk
    rw [hz, Real.norm_eq_abs, abs_of_nonneg (hub z (subset_closure hzk)).1]
    exact (hub z (subset_closure hzk)).2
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
  obtain ⟨F, hF, _, he⟩ := mixed_eigen_lipschitz_at_time IntervalBaseline.length_pos isOpen_ball
    isBounded_ball (convex_ball _ _) hnB WF (CoreParity.fullWeight_symmetry hD hψ hb β n)
    hL hC hW heig (1 / 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) hvb
  have hFE : EqOn F u.value (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) :=
    DomainBasics.continuous_representatives_agree (domain_open isOpen_ball) hF.continuousOn
      u.continuous (V.ae_iff.mp (he.symm.trans hrep))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [← hFE hx, ← hFE hy]
  refine (hF.dist_le_mul x hx y hy).trans ?_
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  change Real.exp (CoreMixed.coreValue hD.le hψ hb β n * ((1 / 2 : ℝ≥0) : ℝ)) * 1 /
    Real.sqrt (2 * ((1 / 2 : ℝ≥0) : ℝ)) ≤ Real.exp 1
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, mul_one_div, mul_one,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_one, div_one]
  exact Real.exp_le_exp.mpr (by linarith)

theorem normalizedCore_gradient_bound {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    {n : ℕ} (hn : 0 < n) (hN : 5 * K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ))
    (hev : CoreMixed.coreValue hD.le (hsmooth.of_le (by simp)) hb β n ≤ 2)
    (u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn) :
    ∀ᵐ z ∂(coreWeight hD.le (hsmooth.of_le (by simp)) hb β n).measure,
      ‖gradientMap (coreWeight hD.le (hsmooth.of_le (by simp)) hb β n) u.pair.val z‖ ≤ Real.exp 1 := by
  have hLip := normalizedCore_lipschitz hsmooth hcompact β hb hD hconv hn hN hev u
  have hub := normalizedCore_bounds hD.le (hsmooth.of_le (by simp)) hb β hn u
  apply graph_gradient_bound_of_closure_lipschitz _ (domain_open isOpen_ball)
    (domain_bounded isBounded_ball) u.pair.val (M := 1) (L := ⟨Real.exp 1, (Real.exp_pos 1).le⟩)
  refine ⟨u.value, hLip, ?_, u.representative⟩
  intro z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (hub z hz).1]
  exact (hub z hz).2

end HotSpots.CoreCold
