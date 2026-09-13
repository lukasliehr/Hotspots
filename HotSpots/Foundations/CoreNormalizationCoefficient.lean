import HotSpots.Foundations.CoreNormalizationProjection
import HotSpots.Foundations.CoreProductGround
import HotSpots.Foundations.CylinderGroundProjection

/-! The actual product projection coefficient in the stipulated integral normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

def profileL2 (D : ℝ) {n : ℕ} (hn : 0 < n) : ScalarL2 (referenceWeight D hn) :=
  scalarMap (referenceWeight D hn) (CoreProduct.groundVector IntervalBaseline.length_pos (D / n)
    hn (ProductGaussian.core_radius_pos hn)).val

def coefficient {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) : ℝ :=
  inner ℝ (scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val) (profileL2 D hn) /
    ‖profileL2 D hn‖ ^ 2

theorem profileL2_ae (D : ℝ) {n : ℕ} (hn : 0 < n) :
    profileL2 D hn =ᵐ[(referenceWeight D hn).measure]
      axialLift n (CoreMixed.profile IntervalBaseline.length_pos (D / n)) :=
  CoreProduct.groundVector_scalar IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)

theorem profileL2_norm_pos (D : ℝ) {n : ℕ} (hn : 0 < n) : 0 < ‖profileL2 D hn‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (CoreProduct.groundVector_nonzero IntervalBaseline.length_pos
    (D / n) hn (ProductGaussian.core_radius_pos hn)))

theorem referencePair_ae {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val =ᵐ[(referenceWeight D hn).measure]
      u.value :=
  (changeWeight_scalar_ae (coreWeight hD hψ hb β n) (referenceWeight D hn) u.pair.val).trans
    ((referenceWeight D hn).ae_iff.mpr ((coreWeight hD hψ hb β n).ae_iff.mp u.representative))

theorem coefficient_integral {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    coefficient hD hψ hb β hn u =
      (∫ z, u.value z * CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z)
        ∂(referenceWeight D hn).measure) /
      (∫ z, CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) ^ 2
        ∂(referenceWeight D hn).measure) := by
  unfold coefficient
  congr 1
  · rw [scalar_inner_integral]
    apply integral_congr_ae
    filter_upwards [referencePair_ae hD hψ hb β hn u, profileL2_ae D hn] with z hz hp
    rw [hz, hp]
    rfl
  · rw [BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [profileL2_ae D hn] with z hz
    rw [hz, Real.norm_eq_abs, sq_abs]
    rfl

theorem projection_eq_coefficient {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    (hzero : mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 0 =
        CoreMixed.baselineSequence D n)
    (hgap : mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 0 <
      mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 1) :
    projection hD hψ hb β hn u = coefficient hD hψ hb β hn u • profileL2 D hn := by
  have hg := CoreProduct.groundVector_eigen IntervalBaseline.length_pos (D / n) hn
    (ProductGaussian.core_radius_pos hn)
  change _ = CoreMixed.baseline IntervalBaseline.length_pos (D / n) at hzero
  rw [← hzero] at hg
  exact mixed_groundProjection_formula IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))
    (referenceWeight D hn) hgap hg
    (scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val)

theorem profile_error_integral {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    ‖scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val -
        coefficient hD hψ hb β hn u • profileL2 D hn‖ ^ 2 =
      ∫ z, (u.value z - coefficient hD hψ hb β hn u *
        CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z)) ^ 2
        ∂(referenceWeight D hn).measure := by
  let V := referenceWeight D hn
  let f := scalarMap V (referencePair hD hψ hb β hn u).val
  let c := coefficient hD hψ hb β hn u
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (c • profileL2 D hn), Lp.coeFn_smul c (profileL2 D hn),
    referencePair_ae hD hψ hb β hn u, profileL2_ae D hn] with z hsub hsm hf hp
  rw [hsub]
  change ‖f z - (c • profileL2 D hn) z‖ ^ 2 = _
  rw [hsm]
  change ‖f z - c * profileL2 D hn z‖ ^ 2 = _
  rw [hf, hp, Real.norm_eq_abs, sq_abs]
  rfl

end HotSpots.CoreNormalization
