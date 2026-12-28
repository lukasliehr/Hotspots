import HotSpots.Core.Normalization.CoreNormalizationHeatData
import HotSpots.Core.Normalization.CoreGaussianHeatMixing
import HotSpots.Core.Normalization.CoreMixedProfileHeat
import HotSpots.Core.Normalization.CylinderEigenHeatBound
import HotSpots.Core.Normalization.IntervalSurvivalPointwise
import HotSpots.Barrel.OuterTrace.ClosureOrderBounds

/-! A pointwise normalized-core bound from the actual heat comparison and Gaussian mixing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold

private theorem survival_algebra {la lb t S C E : ℝ} (hE : 0 ≤ E)
    (hS : Real.exp (lb * t) * S ≤ C) :
    Real.exp (la * t) * (S * E) ≤ C * Real.exp ((la - lb) * t) * E := by
  have hh := mul_le_mul_of_nonneg_right hS (mul_nonneg (Real.exp_pos ((la - lb) * t)).le hE)
  have he : Real.exp (la * t) = Real.exp (lb * t) * Real.exp ((la - lb) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith [hh]

theorem value_heat_bound {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {L : ℝ≥0} (hL : LipschitzOnWith L u.value
      (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))))
    {K C t : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ GaussianBall.ouDomain n, ‖gradient (CoreMixed.parameterFamily ψ β b n) y‖ ≤ K)
    (ht : 0 < t)
    (hS : ∀ x ∈ Icc 0 4, Real.exp (CoreMixed.baselineSequence D n * t) *
      Interval.survivalValue IntervalBaseline.length_pos
        (ProductCylinderWeight.intervalWeight IntervalBaseline.length_pos 2 (D / n))
        t.toNNReal (Real.toNNReal_pos.mpr ht) x ≤ C) :
    ∀ z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      u.value z ≤ coefficient hD hψ hb β hn u *
        Real.exp ((CoreMixed.coreValue hD hψ hb β n - CoreMixed.baselineSequence D n) * t) *
          CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) +
        C * Real.exp ((CoreMixed.coreValue hD hψ hb β n - CoreMixed.baselineSequence D n) * t) *
          ((∫ y, fiberError hD hψ hb β hn u y ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) +
            4 * (L : ℝ) * Real.sqrt n * Real.exp (-2 * t) + 2 * K * L) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let n := k + 1
  let W := coreWeight hD hψ hb β n
  let WB := GaussianBall.ouWeight hn
  letI : CompactSpace (closure (GaussianBall.ouDomain n)) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain n)) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  let c := coefficient hD hψ hb β hn u
  let ev := CoreMixed.coreValue hD hψ hb β n
  let base := CoreMixed.baselineSequence D n
  let E := (∫ y, fiberError hD hψ hb β hn u y ∂WB.measure) +
    4 * (L : ℝ) * Real.sqrt n * Real.exp (-2 * t) + 2 * K * L
  let S := Interval.survivalValue IntervalBaseline.length_pos
    (ProductCylinderWeight.intervalWeight IntervalBaseline.length_pos 2 (D / n))
      t.toNNReal (Real.toNNReal_pos.mpr ht)
  have hE : 0 ≤ E := by
    have hm : 0 ≤ ∫ y, fiberError hD hψ hb β hn u y ∂WB.measure := by
      apply integral_nonneg_of_ae
      filter_upwards [GaussianBall.ae_mem_ball n hn (ProductGaussian.core_radius_pos hn)] with y hy
      exact (fiberError_bounds hD hψ hb β hn u (ball_subset_closedBall hy)).1
    dsimp only [E]
    positivity
  have ha := CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b (n := n)
  have hmix := CoreProduct.gaussian_heat_transverse_mixing k IntervalBaseline.length_pos (D / n)
    W ha (coreWeight_density hD hψ hb β n) hK0
      (fun y _ => (CoreMixed.parameterFamily_range ψ β hb n y).1) hK L
      (fiberClosure hD hψ hb β hn u hL) (fiberClosure_lipschitz hD hψ hb β hn u hL)
      (fiberClosure_nonneg hD hψ hb β hn u hL) ht
  dsimp only at hmix
  rw [fiberClosure_input hD hψ hb β hn u hL] at hmix
  have hmean := integral_congr_ae (fiberL2_ae hD hψ hb β hn u hL)
  rw [hmean] at hmix
  have hG : ∀ᵐ z ∂W.measure,
      mixedHeat IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
        (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W t.toNNReal
          (fiberLift hD hψ hb β hn u hL) z ≤ S (axial n z) * E := by
    filter_upwards [hmix, W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hz hzD
    apply hz.trans
    have hSn := (Interval.survivalValue_bounds IntervalBaseline.length_pos
      (ProductCylinderWeight.intervalWeight IntervalBaseline.length_pos 2 (D / n))
      t.toNNReal (Real.toNNReal_pos.mpr ht) (Ioo_subset_Icc_self hzD.1)).1
    apply mul_le_mul_of_nonneg_left _ hSn
    have hcorr := (CoreProduct.heatCorrection_bounds (by norm_num : (0 : ℝ) ≤ 4) hK0 L.coe_nonneg ht.le).2
    dsimp only [E]
    simp only [n, WB, Nat.cast_add, Nat.cast_one]
    exact add_le_add le_rfl (hcorr.trans_eq (by ring))
  have hP := CoreMixed.profile_heat_rescaled IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W ha.continuous.aemeasurable
      (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y) (coreWeight_density hD hψ hb β n) ht.le
  have hh := eigen_profile_heat_bound IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W ev base c
    (coefficient_nonneg hD hψ hb β hn u) u.pair
    (CoreMixed.test IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W (D / n))
    (fiberLift hD hψ hb β hn u hL) u.eigen (scalar_le_profile_add_fiber hD hψ hb β hn u hL) ht.le
    (fun z => CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z)) (fun z => S (axial n z) * E) hP hG
  have hout : ∀ᵐ z ∂W.measure,
      u.value z ≤ c * Real.exp ((ev - base) * t) * CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) +
        C * Real.exp ((ev - base) * t) * E := by
    filter_upwards [hh, u.representative,
      W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hz hu hzD
    change scalarMap W u.pair.val z ≤ c * Real.exp ((ev - base) * t) *
      CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + Real.exp (ev * t) * (S (axial n z) * E) at hz
    change scalarMap W u.pair.val z = u.value z at hu
    rw [hu] at hz
    exact hz.trans (add_le_add le_rfl (survival_algebra hE (hS _ (Ioo_subset_Icc_self hzD.1))))
  apply DomainBasics.closure_le_of_ae (domain_open isOpen_ball) u.continuous _ (W.ae_iff.mp hout)
  exact (continuousOn_const.mul (axialLift_continuousOn_closure
    (CoreMixed.profile_smooth IntervalBaseline.length_pos (D / n)).continuousOn)).add continuousOn_const

end HotSpots.CoreNormalization
