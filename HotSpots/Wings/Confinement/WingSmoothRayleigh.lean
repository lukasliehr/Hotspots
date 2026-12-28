import HotSpots.Wings.Confinement.WingFixedMoments
import HotSpots.Wings.Confinement.WingMassReflection
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Core.Interval.SpectralVariance

/-! Actual first wing eigenvalues and fixed smooth odd Rayleigh tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def spectrum (ell : ℝ) := convexSpectrum (weight hc hm hM hn hE ell) (Nat.succ_pos n)
  (Wing.domain_open n m) (domain_bounded n m) (slab_convex (convex_ball 0 _)) (Wing.domain_nonempty hn hm)

def firstValue (ell : ℝ) : ℝ := Variational.formValue (scalarMap (weight hc hm hM hn hE ell))
  (spectrum hc hm hM hn hE ell) 1

theorem firstValue_pos (ell : ℝ) : 0 < firstValue hc hm hM hn hE ell :=
  convexSpectrum_first_positive (weight hc hm hM hn hE ell) (Nat.succ_pos n)
    (Wing.domain_open n m) (domain_bounded n m) (slab_convex (convex_ball 0 _)) (Wing.domain_nonempty hn hm)

theorem odd_mean_zero (he : ∀ z, E (reflection n z) = E z) (ell : ℝ)
    {f : Space (n + 1) → ℝ} (hf : ∀ z, f (reflection n z) = -f z) :
    (∫ z, f z ∂(weight hc hm hM hn hE ell).measure) = 0 := by
  have h := (weight_reflection_preserving hc hm hM hn hE he ell).integral_comp
    (reflection n).toHomeomorph.measurableEmbedding f
  have hfun : (fun z => f (reflection n z)) = fun z => -f z := funext hf
  rw [hfun, integral_neg] at h
  linarith

theorem firstValue_le_odd_rayleigh (he : ∀ z, E (reflection n z) = E z) (ell : ℝ)
    {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f)
    (hodd : ∀ z, f (reflection n z) = -f z)
    (hpos : 0 < ∫ z in domain n m, density E c m ell z * f z ^ 2) :
    firstValue hc hm hM hn hE ell ≤
      (∫ z in domain n m, density E c m ell z * ‖gradient f z‖ ^ 2) /
        (∫ z in domain n m, density E c m ell z * f z ^ 2) := by
  let W := weight hc hm hM hn hE ell
  have hz : Variational.formValue (scalarMap W) (spectrum hc hm hM hn hE ell) 0 = 0 :=
    convexSpectrum_zero W (Nat.succ_pos n) (Wing.domain_open n m) (domain_bounded n m)
      (slab_convex (convex_ball 0 _)) (Wing.domain_nonempty hn hm)
  have h := first_raw_energy_of_integral_zero W (Wing.domain_open n m)
    (slab_convex (convex_ball 0 _)).isPreconnected (spectrum hc hm hM hn hE ell) hz
    (hasH1Gradient_test hf hcomp) (odd_mean_zero hc hm hM hn hE he ell hodd)
  rw [W.integral_real_density (weight_density hc hm hM hn hE ell) (fun z => f z ^ 2),
    W.integral_real_density (weight_density hc hm hM hn hE ell) (fun z => ‖gradient f z‖ ^ 2)] at h
  exact (le_div_iff₀ hpos).mpr h

include hc hm hM hn hE in
theorem smooth_rayleigh_tendsto (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hpos : 0 < ∫ z in CorePotential.core n, coreDensity E z * f z ^ 2) :
    Tendsto (fun ell : ℝ => (∫ z in domain n m, density E c m ell z * ‖gradient f z‖ ^ 2) /
      (∫ z in domain n m, density E c m ell z * f z ^ 2)) atTop
      (𝓝 ((∫ z in CorePotential.core n, coreDensity E z * ‖gradient f z‖ ^ 2) /
        (∫ z in CorePotential.core n, coreDensity E z * f z ^ 2))) :=
  (fixed_nonnegative_moment_tendsto hc hm hM hn hE he hP
    ((continuous_gradient hf).norm.pow 2).continuousOn (fun _ _ => sq_nonneg _)).div
    (fixed_nonnegative_moment_tendsto hc hm hM hn hE he hP
      (hf.continuous.pow 2).continuousOn (fun _ _ => sq_nonneg _)) hpos.ne'

theorem firstValue_eventually_lt_test (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f)
    (hodd : ∀ z, f (reflection n z) = -f z)
    (hpos : 0 < ∫ z in CorePotential.core n, coreDensity E z * f z ^ 2)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell <
      (∫ z in CorePotential.core n, coreDensity E z * ‖gradient f z‖ ^ 2) /
        (∫ z in CorePotential.core n, coreDensity E z * f z ^ 2) + eps := by
  have hp := (fixed_nonnegative_moment_tendsto hc hm hM hn hE he hP
    (hf.continuous.pow 2).continuousOn (fun _ _ => sq_nonneg _)).eventually (lt_mem_nhds hpos)
  have hlim := (smooth_rayleigh_tendsto hc hm hM hn hE he hP (hf.of_le (by simp)) hpos).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ heps))
  filter_upwards [hp, hlim] with ell hpos hlim
  exact (firstValue_le_odd_rayleigh hc hm hM hn hE he ell hf hcomp hodd hpos).trans_lt hlim

end HotSpots.Wing
