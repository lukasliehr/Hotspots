import HotSpots.Wings.Confinement.WingRightBarrier
import HotSpots.Wings.Confinement.WingReflection

/-! Both actual pure wings satisfy the weak affine barrier. Continuous
representatives satisfy the same bounds on both closures. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing

open Cylinder WeightedSobolev

def pureLeftDomain (n : ℕ) (m a : ℝ) : Set (Space (n + 1)) :=
  slab (-(4 + length m)) (-(4 + a)) (ball (0 : Space n) (2 * Real.sqrt n))

theorem pureLeft_subset {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    pureLeftDomain n m a ⊆ Wing.domain n m := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, length_pos hm]⟩, hz.2⟩

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z)

theorem pureLeft_barrier {ell a lam L beta C H : ℝ}
    (hell : 0 < ell) (ha : 0 ≤ a) (haL : a < length m)
    (hL : 0 ≤ L) (hellL : L < ell) (hbeta : 0 < beta) (hC : 0 < C)
    (hlarge : 2 * (L + 1) ≤ beta * C) (hsmall : beta * length m / Real.sqrt ell ≤ 1)
    (hCa : C / Real.sqrt ell ≤ a) (hlam : 0 ≤ lam) (hlamL : lam ≤ L) (hH : 0 ≤ H)
    (hPure : ∀ z ∈ Icc a (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      potential E c m ell (point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y))
    (F : graph (weight hc hm hM hn hE ell)) (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) lam F)
    (htrace : ∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
      |rightEntranceTrace hc hm hM hn hE ell ha haL (reflectGraph hc hm hM hn hE he ell F) y| ≤ H) :
    ∀ᵐ z ∂volume.restrict (pureLeftDomain n m a),
      |scalarMap (weight hc hm hM hn hE ell) F z| ≤
        H * affineAxial n 4 (beta / Real.sqrt ell) (reflection n z) := by
  let W := weight hc hm hM hn hE ell
  have hright := pureRight_barrier hc hm hM hn hE hell ha haL hL hellL hbeta hC hlarge hsmall hCa
    hlam hlamL hH hPure (reflectGraph hc hm hM hn hE he ell F)
    (reflectGraph_eigen hc hm hM hn hE he ell hF) htrace
  have hrep := ae_restrict_of_ae_restrict_of_subset (pureRight_subset hm ha)
    (W.ae_iff.mp (reflectGraph_scalar hc hm hM hn hE he ell F))
  have hraw : ∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
      |scalarMap W F (reflection n z)| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) z := by
    filter_upwards [hright, hrep] with z hz hez
    rwa [hez] at hz
  have h := (reflection_slab_preserving (4 + a) (4 + length m)
    (ball (0 : Space n) (2 * Real.sqrt n))).quasiMeasurePreserving.ae hraw
  simpa only [reflection_involutive, W, pureLeftDomain] using h

theorem wing_barrier_closure {ell a k H : ℝ} (ha : 0 ≤ a)
    (F : graph (weight hc hm hM hn hE ell))
    (hright : ∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
      |scalarMap (weight hc hm hM hn hE ell) F z| ≤ H * affineAxial n 4 k z)
    (hleft : ∀ᵐ z ∂volume.restrict (pureLeftDomain n m a),
      |scalarMap (weight hc hm hM hn hE ell) F z| ≤ H * affineAxial n 4 k (reflection n z))
    {f : Space (n + 1) → ℝ} (hf : ContinuousOn f (closure (Wing.domain n m)))
    (hrep : scalarMap (weight hc hm hM hn hE ell) F =ᵐ[(weight hc hm hM hn hE ell).measure] f) :
    (∀ z ∈ closure (pureRightDomain n m a), |f z| ≤ H * affineAxial n 4 k z) ∧
    (∀ z ∈ closure (pureLeftDomain n m a), |f z| ≤ H * affineAxial n 4 k (reflection n z)) := by
  have hbase := (weight hc hm hM hn hE ell).ae_iff.mp hrep
  constructor
  · apply DomainBasics.closure_le_of_ae (slab_open isOpen_ball)
      (hf.mono (closure_mono (pureRight_subset hm ha))).abs
      (continuous_const.mul (affineAxial_continuous n 4 k)).continuousOn
    filter_upwards [hright, ae_restrict_of_ae_restrict_of_subset (pureRight_subset hm ha) hbase] with z hz hez
    rwa [← hez]
  · apply DomainBasics.closure_le_of_ae (slab_open isOpen_ball)
      (hf.mono (closure_mono (pureLeft_subset hm ha))).abs
      (continuous_const.mul ((affineAxial_continuous n 4 k).comp (reflection n).continuous)).continuousOn
    filter_upwards [hleft, ae_restrict_of_ae_restrict_of_subset (pureLeft_subset hm ha) hbase] with z hz hez
    rwa [← hez]

theorem uniform_wing_barrier :
    ∃ C : ℝ, 0 < C ∧ ∀ (ell a lam L beta H : ℝ), 0 < ell → ∀ ha : 0 ≤ a,
      ∀ haL : a < length m, 0 ≤ L → L < ell → 0 < beta →
      2 * (L + 1) ≤ beta * C → beta * length m / Real.sqrt ell ≤ 1 →
      C / Real.sqrt ell ≤ a → 0 ≤ lam → lam ≤ L → 0 ≤ H →
      ∀ F : graph (weight hc hm hM hn hE ell), IsFormEigenfunction (weight hc hm hM hn hE ell) lam F →
      (∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
        |rightEntranceTrace hc hm hM hn hE ell ha haL F y| ≤ H) →
      (∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
        |rightEntranceTrace hc hm hM hn hE ell ha haL (reflectGraph hc hm hM hn hE he ell F) y| ≤ H) →
      (∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
        |scalarMap (weight hc hm hM hn hE ell) F z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) z) ∧
      (∀ᵐ z ∂volume.restrict (pureLeftDomain n m a),
        |scalarMap (weight hc hm hM hn hE ell) F z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) (reflection n z)) ∧
      (∀ f : Space (n + 1) → ℝ, ContinuousOn f (closure (Wing.domain n m)) →
        scalarMap (weight hc hm hM hn hE ell) F =ᵐ[(weight hc hm hM hn hE ell).measure] f →
        (∀ z ∈ closure (pureRightDomain n m a), |f z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) z) ∧
        (∀ z ∈ closure (pureLeftDomain n m a), |f z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) (reflection n z))) := by
  obtain ⟨C, hC, hPure⟩ := potential_pure_threshold hc hm hM hE.continuous he
  refine ⟨C, hC, ?_⟩
  intro ell a lam L beta H hell ha haL hL hellL hbeta hlarge hsmall hCa hlam hlamL hH F hF htr htl
  have hp : ∀ z ∈ Icc a (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      potential E c m ell (point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y) :=
    fun z hz y hy => (hPure ell hell z ⟨hCa.trans hz.1, hz.2⟩ y hy).1
  have hr := pureRight_barrier hc hm hM hn hE hell ha haL hL hellL hbeta hC hlarge hsmall hCa
    hlam hlamL hH hp F hF htr
  have hl := pureLeft_barrier hc hm hM hn hE he hell ha haL hL hellL hbeta hC hlarge hsmall hCa
    hlam hlamL hH hp F hF htl
  exact ⟨hr, hl, fun f hf hrep => wing_barrier_closure hc hm hM hn hE ha F hr hl hf hrep⟩

end HotSpots.Wing
