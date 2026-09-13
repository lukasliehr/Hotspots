import HotSpots.Foundations.CoreNormalizationRemainder
import HotSpots.Foundations.CylinderFiberEnergy
import HotSpots.Foundations.GaussianBallIntegration

/-! Actual fiber errors, their transverse regularity, and the integrated energy estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

def error {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    (z : Space (n + 1)) : ℝ :=
  u.value z - coefficient hD hψ hb β hn u * CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z)

def fiberError {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) : Space n → ℝ :=
  fiberSup 4 (error hD hψ hb β hn u)

theorem error_continuous {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    ContinuousOn (error hD hψ hb β hn u) (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) :=
  u.continuous.sub (continuousOn_const.mul
    (axialLift_continuousOn_closure (CoreMixed.profile_smooth IntervalBaseline.length_pos (D / n)).continuousOn))

theorem remainderPair_ae {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    scalarMap (referenceWeight D hn) (remainderPair hD hψ hb β hn u).val =ᵐ[(referenceWeight D hn).measure]
      error hD hψ hb β hn u := by
  rw [remainderPair_scalar]
  let f := scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val
  let c := coefficient hD hψ hb β hn u
  filter_upwards [Lp.coeFn_sub f (c • profileL2 D hn), Lp.coeFn_smul c (profileL2 D hn),
    referencePair_ae hD hψ hb β hn u, profileL2_ae D hn] with z hsub hsm hf hp
  rw [hsub]
  change f z - (c • profileL2 D hn) z = _
  rw [hsm]
  change f z - c * profileL2 D hn z = _
  rw [hf, hp]
  rfl

theorem fiberError_lipschitz {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {L : ℝ≥0} (hL : LipschitzOnWith L u.value
      (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))) :
    LipschitzOnWith L (fiberError hD hψ hb β hn u) (closedBall 0 (2 * Real.sqrt n)) := by
  rw [← closure_ball 0 (ProductGaussian.core_radius_pos hn).ne']
  apply fiberSup_lipschitz IntervalBaseline.length_pos (error_continuous hD hψ hb β hn u)
  intro x hx y hy z hz
  have hh := hL.dist_le_mul _ (point_mem_closure IntervalBaseline.length_pos hx hy)
    _ (point_mem_closure IntervalBaseline.length_pos hx hz)
  have hd : dist (point n (x, y)) (point n (x, z)) = dist y z := by
    rw [dist_eq_norm, ← map_sub]
    simp only [Prod.mk_sub_mk, sub_self]
    have he := norm_sq_split n (point n (0, y - z))
    simp only [coordinate_point, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at he
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (point n (0, y - z)), norm_nonneg (y - z)]
  rw [hd, Real.dist_eq] at hh
  simpa only [error, ProductCylinderWeight.cylinder_point_axial, sub_sub_sub_cancel_right] using hh

theorem fiberError_memLp {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {L : ℝ≥0} (hL : LipschitzOnWith L u.value
      (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))) :
    MemLp (fiberError hD hψ hb β hn u) 2 (GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) :=
  GaussianBall.continuousOn_memLp n hn (ProductGaussian.core_radius_pos hn)
    (fiberError_lipschitz hD hψ hb β hn u hL).continuousOn 2

theorem fiberError_energy_bound {ψ : ℝ → ℝ} {D b ε₀ : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    {L : ℝ≥0} (hL : LipschitzOnWith L u.value
      (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))) (hε : D / n ∈ Icc 0 ε₀) :
    (∫ y, fiberError hD hψ hb β hn u y ^ 2 ∂GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)) ≤
      ((2 / 4 + 2 * 4) / (Real.exp (-2 * 4 - ε₀ * 4 ^ 2) / 4)) *
        (‖scalarMap (referenceWeight D hn) (remainderPair hD hψ hb β hn u).val‖ ^ 2 +
          energy (referenceWeight D hn) (remainderPair hD hψ hb β hn u).val
            (remainderPair hD hψ hb β hn u).val) := by
  let W := referenceWeight D hn
  let v := (remainderPair hD hψ hb β hn u).val
  have hw := (hasH1Gradient W v).congr (W.ae_iff.mp (remainderPair_ae hD hψ hb β hn u)) (EventuallyEq.rfl)
  have hh := integral_fiberSup_sq_le IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))
    (IntervalPerturbation.probabilityWeight IntervalBaseline.length_pos 2 (D / n))
    (GaussianBall.weight n hn (ProductGaussian.core_radius_pos hn))
    (show 0 < Real.exp (-2 * 4 - ε₀ * 4 ^ 2) / 4 by positivity)
    (IntervalPerturbation.probabilityWeight_density_lower IntervalBaseline.length_pos (by norm_num) hε)
    (error_continuous hD hψ hb β hn u) hw (fiberError_memLp hD hψ hb β hn u hL).integrable_sq
  have hnorm : ‖scalarMap W v‖ ^ 2 = ∫ z, error hD hψ hb β hn u z ^ 2 ∂W.measure := by
    rw [BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [remainderPair_ae hD hψ hb β hn u] with z hz
    rw [hz, Real.norm_eq_abs, sq_abs]
  have he : energy W v v = ∫ z, ‖gradientMap W v z‖ ^ 2 ∂W.measure := by
    rw [energy_integral]
    simp only [real_inner_self_eq_norm_sq]
  rw [hnorm, he]
  exact hh

end HotSpots.CoreNormalization
