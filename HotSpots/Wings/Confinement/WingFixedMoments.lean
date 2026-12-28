import HotSpots.Wings.Confinement.WingOuterDomain
import HotSpots.Wings.Confinement.WingMassAsymptotics

/-! Fixed continuous nonnegative moments converge to their actual core moments. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

include hc hm hM hn hE

theorem weighted_fixed_integrable (ell : ℝ) {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain n m))) :
    IntegrableOn (fun z => density E c m ell z * f z) (domain n m) :=
  (((density_continuousOn_closure hc hm hM hn hE ell).mul hf).integrableOn_compact
    (domain_bounded n m).isCompact_closure).mono_set subset_closure

omit hc hM hn hE in
theorem fixed_moment_split (ell : ℝ) {f : Space (n + 1) → ℝ}
    (hi : IntegrableOn (fun z => density E c m ell z * f z) (domain n m))
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z) :
    (∫ z in domain n m, density E c m ell z * f z) -
      (∫ z in CorePotential.core n, coreDensity E z * f z) =
      ∫ z in outerDomain n m, density E c m ell z * f z := by
  have hcore : (∫ z in CorePotential.core n, density E c m ell z * f z) =
      ∫ z in CorePotential.core n, coreDensity E z * f z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (slab_open isOpen_ball).measurableSet] with z hz
    exact congrArg (fun w : ℝ => w * f z) (density_core c m ell (subset_closure hz) (hP z hz))
  have hfull := integral_domain_split hm hi
  have houter := outerDomain_integral hm hi
  rw [hcore] at hfull
  linarith

theorem outer_density_mass (ell : ℝ) (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z) :
    (∫ z in outerDomain n m, density E c m ell z) = normalization E c m ell - coreNormalization E := by
  have h := fixed_moment_split hm ell
    (show IntegrableOn (fun z => density E c m ell z * (1 : ℝ)) (domain n m) by
      simpa only [mul_one] using density_integrable hc hm hM hn hE ell) hP
  simpa only [mul_one, normalization, coreNormalization] using h.symm

theorem fixed_nonnegative_moment_tendsto
    (he : ∀ z, E (reflection n z) = E z)
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    {f : Space (n + 1) → ℝ} (hf : ContinuousOn f (closure (domain n m)))
    (hp : ∀ z ∈ domain n m, 0 ≤ f z) :
    Tendsto (fun ell : ℝ => ∫ z in domain n m, density E c m ell z * f z) atTop
      (𝓝 (∫ z in CorePotential.core n, coreDensity E z * f z)) := by
  obtain ⟨M, hMf⟩ := (domain_bounded n m).isCompact_closure.exists_bound_of_continuousOn hf
  have hlim : Tendsto (fun ell : ℝ => M * (normalization E c m ell - coreNormalization E)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      ((normalization_tendsto hc hm hM hn hE he hP).sub_const (coreNormalization E)).const_mul M
  have hlo : ∀ ell : ℝ, 0 ≤ ∫ z in outerDomain n m, density E c m ell z * f z := by
    intro ell
    apply setIntegral_nonneg (show MeasurableSet (outerDomain n m) from
      (domain_open n m).measurableSet.diff isClosed_closure.measurableSet)
    intro z hz
    exact mul_nonneg (density_pos E c m ell z).le (hp z hz.1)
  have hhi : ∀ ell : ℝ, (∫ z in outerDomain n m, density E c m ell z * f z) ≤
      M * (normalization E c m ell - coreNormalization E) := by
    intro ell
    rw [← outer_density_mass hc hm hM hn hE ell hP, ← integral_const_mul]
    apply setIntegral_mono_on ((weighted_fixed_integrable hc hm hM hn hE ell hf).mono_set (fun _ hz => hz.1))
      (((density_integrable hc hm hM hn hE ell).mono_set (fun _ hz => hz.1)).const_mul M)
      ((domain_open n m).measurableSet.diff isClosed_closure.measurableSet)
    intro z hz
    calc
      _ ≤ density E c m ell z * M := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hMf z (subset_closure hz.1))) (density_pos E c m ell z).le
      _ = _ := mul_comm _ _
  have houter := squeeze_zero' (Eventually.of_forall hlo) (Eventually.of_forall hhi) hlim
  have hdiff : Tendsto (fun ell : ℝ => (∫ z in domain n m, density E c m ell z * f z) -
      (∫ z in CorePotential.core n, coreDensity E z * f z)) atTop (𝓝 0) :=
    houter.congr fun ell => (fixed_moment_split hm ell
      (weighted_fixed_integrable hc hm hM hn hE ell hf) hP).symm
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (∫ z in CorePotential.core n, coreDensity E z * f z)

end HotSpots.Wing
