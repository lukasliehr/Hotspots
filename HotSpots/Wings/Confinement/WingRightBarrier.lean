import HotSpots.Wings.Confinement.WingBarrierCoefficient
import HotSpots.Wings.Confinement.WingMixedComparison
import HotSpots.Sobolev.Cylinder.SlabRestrictedEigenTests

/-! The actual full eigenfunction satisfies the affine barrier on its pure
right wing. Its entrance trace is the trace of the constructed restriction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing

open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def restrictPureRight (ell : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    graph (weight hc hm hM hn hE ell) →L[ℝ] graph (pureRightWeight hc hm hM hn hE ell ha) :=
  restrictTo (weight hc hm hM hn hE ell) (pureRightWeight hc hm hM hn hE ell ha) (pureRight_subset hm ha)

def rightEntranceTrace (ell : ℝ) {a : ℝ} (ha : 0 ≤ a) (haL : a < length m) :
    graph (weight hc hm hM hn hE ell) →L[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : Space n) (2 * Real.sqrt n))) :=
  (weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
    (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
    (pureRightWeight hc hm hM hn hE ell ha)).comp (restrictPureRight hc hm hM hn hE ell ha)

theorem rightEntranceTrace_of_continuous_rep (ell : ℝ) {a : ℝ} (ha : 0 ≤ a) (haL : a < length m)
    (F : graph (weight hc hm hM hn hE ell)) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (Wing.domain n m)))
    (hrep : scalarMap (weight hc hm hM hn hE ell) F =ᵐ[(weight hc hm hM hn hE ell).measure] f) :
    rightEntranceTrace hc hm hM hn hE ell ha haL F =ᵐ[volume.restrict (ball (0 : Space n) (2 * Real.sqrt n))]
      (fun y => f (point n (4 + a, y))) := by
  let W := weight hc hm hM hn hE ell
  let V := pureRightWeight hc hm hM hn hE ell ha
  have hrestrict : scalarMap V (restrictPureRight hc hm hM hn hE ell ha F) =ᵐ[V.measure] f :=
    (restrictTo_scalar W V (pureRight_subset hm ha) F).trans (subset_ae W V (pureRight_subset hm ha) hrep)
  exact weightedSlabTrace_of_continuous_rep (by linarith : 4 + a < 4 + length m)
    isOpen_ball isBounded_ball (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    false V (restrictPureRight hc hm hM hn hE ell ha F)
    (hf.mono (closure_mono (pureRight_subset hm ha))) hrestrict

theorem pureRightWeight_gaussian {ell a : ℝ} (ha : 0 ≤ a)
    (hPure : ∀ z ∈ Icc a (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      potential E c m ell (point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y)) :
    (fun z => ((pureRightWeight hc hm hM hn hE ell ha).density z : ℝ))
      =ᵐ[volume.restrict (pureRightDomain n m a)] slabGaussianDensity ell 4 (radial c m) := by
  filter_upwards [pureRightWeight_density hc hm hM hn hE ell ha,
    ae_restrict_mem (slab_open isOpen_ball).measurableSet] with z hz hzD
  rw [hz]
  have hp := hPure ((coordinate n z).1 - 4)
    ⟨by linarith [hzD.1.1], by linarith [hzD.1.2]⟩ (coordinate n z).2 (ball_subset_closedBall hzD.2)
  have he : point n (4 + ((coordinate n z).1 - 4), (coordinate n z).2) = z := by
    rw [show 4 + ((coordinate n z).1 - 4) = (coordinate n z).1 by ring, point_coordinate]
  rw [he] at hp
  change Real.exp (-potential E c m ell z) = Real.exp _
  rw [hp]
  congr 1
  ring

theorem pureRight_barrier {ell a lam L beta C H : ℝ}
    (hell : 0 < ell) (ha : 0 ≤ a) (haL : a < length m)
    (hL : 0 ≤ L) (hellL : L < ell) (hbeta : 0 < beta) (hC : 0 < C)
    (hlarge : 2 * (L + 1) ≤ beta * C) (hsmall : beta * length m / Real.sqrt ell ≤ 1)
    (hCa : C / Real.sqrt ell ≤ a) (hlam : 0 ≤ lam) (hlamL : lam ≤ L) (hH : 0 ≤ H)
    (hPure : ∀ z ∈ Icc a (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      potential E c m ell (point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y))
    (F : graph (weight hc hm hM hn hE ell)) (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) lam F)
    (htrace : ∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
      |rightEntranceTrace hc hm hM hn hE ell ha haL F y| ≤ H) :
    ∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
      |scalarMap (weight hc hm hM hn hE ell) F z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) z := by
  let W := weight hc hm hM hn hE ell
  let V := pureRightWeight hc hm hM hn hE ell ha
  have hball : (ball (0 : Space n) (2 * Real.sqrt n)).Nonempty :=
    nonempty_ball.mpr (CoreMarginal.radius_pos hn)
  have hrad : ∀ y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)),
      0 < radial c m y ∧ radial c m y ≤ 1 := by
    intro y hy
    have hy2 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hy)
    have h := radial_bounds hc hm (hM y (by linarith [Real.sqrt_nonneg (n : ℝ)]))
    exact ⟨by linarith [h.1], h.2⟩
  have hcoeff : ∀ z ∈ pureRightDomain n m a,
      lam * affineAxial n 4 (beta / Real.sqrt ell) z ≤
        beta / Real.sqrt ell * gaussianDrift ell 4 (radial c m) z := by
    intro z hz
    have hr := hrad (coordinate n z).2 (subset_closure hz.2)
    have h := barrier_coefficient hell hL hbeta hC hlarge hsmall
      (show C / Real.sqrt ell ≤ (coordinate n z).1 - 4 by linarith [hz.1.1])
      (show (coordinate n z).1 - 4 ≤ length m by linarith [hz.1.2]) hr.1 hr.2 hlam hlamL
    change lam * (1 + beta / Real.sqrt ell * ((coordinate n z).1 - 4)) ≤ _
    exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)).trans h
  have hweak (v : graph V)
      (hv0 : weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
        (convex_ball 0 _) hball false V v = 0) :
      energy V (restrictPureRight hc hm hM hn hE ell ha F) v =
        lam * inner ℝ (scalarMap V (restrictPureRight hc hm hM hn hE ell ha F)) (scalarMap V v) := by
    exact restricted_eigenfunction_zero_entrance_tests
      (by linarith [length_pos hm] : -4 - length m < 4 + a)
      (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball (convex_ball 0 _) hball
      W V rfl hF v hv0
  have h := gaussian_affine_barrier (by linarith : 4 + a < 4 + length m) (by linarith : (4 : ℝ) ≤ 4 + a)
    hell (hlamL.trans_lt hellL) isOpen_ball isBounded_ball (convex_ball 0 _) hball
    (radial_contDiff c m).continuous.continuousOn hrad V
    (pureRightWeight_gaussian hc hm hM hn hE ha hPure)
    (div_pos hbeta (Real.sqrt_pos.mpr hell)).le hH hcoeff
    (restrictPureRight hc hm hM hn hE ell ha F) htrace hweak
  filter_upwards [h, V.ae_iff.mp (restrictTo_scalar W V (pureRight_subset hm ha) F)] with z hz he
  change scalarMap V (restrictPureRight hc hm hM hn hE ell ha F) z = scalarMap W F z at he
  rwa [he] at hz

end HotSpots.Wing
