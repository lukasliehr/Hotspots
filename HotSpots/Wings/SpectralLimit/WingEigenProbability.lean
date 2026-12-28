import HotSpots.Wings.Confinement.WingSmoothRayleigh
import HotSpots.Wings.SpectralLimit.WingCoreRestriction
import HotSpots.Wings.SpectralLimit.WeightedProbabilityEigen

/-! Actual probability-unit wing eigenfunctions and the core-to-full energy inequality. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem probability_unit_first_exists (ell : ℝ) :
    ∃ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F ∧
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) = 1 :=
  exists_probability_unit_eigen (weight hc hm hM hn hE ell)
    (open_domain_measure_ne_zero (domain_open n m) (domain_nonempty hn hm))
    (Variational.formVector_eigen _ (spectrum hc hm hM hn hE ell) 1)

theorem first_eigen_probability_mean (ell : ℝ) {F : graph (weight hc hm hM hn hE ell)}
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F) :
    (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ∂probability hc hm hM hn hE ell) = 0 :=
  probability_eigen_mean (weight hc hm hM hn hE ell)
    (open_domain_measure_ne_zero (domain_open n m) (domain_nonempty hn hm)) hF (firstValue_pos hc hm hM hn hE ell).ne'

theorem first_eigen_probability_energy (ell : ℝ) {F : graph (weight hc hm hM hn hE ell)}
    (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F)
    (hunit : (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) = 1) :
    (∫ z, ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2 ∂probability hc hm hM hn hE ell) =
      firstValue hc hm hM hn hE ell :=
  probability_eigen_energy (weight hc hm hM hn hE ell)
    (open_domain_measure_ne_zero (domain_open n m) (domain_nonempty hn hm)) hF hunit

theorem core_energy_le_probability (V : Weight (CorePotential.core n)) (ell : ℝ) {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z) (F : graph (weight hc hm hM hn hE ell)) :
    energy V (coreRestriction hc hm hM hn hE V ell F) (coreRestriction hc hm hM hn hE V ell F) ≤
      (normalization E c m ell / a) *
        (∫ z, ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2 ∂probability hc hm hM hn hE ell) := by
  have heq : (∫ z in CorePotential.core n, coreDensity E z * ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2) =
      ∫ z in CorePotential.core n, density E c m ell z * ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (Cylinder.slab_open isOpen_ball).measurableSet] with z hz
    exact congrArg (fun w : ℝ => w * ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2)
      (density_core c m ell (subset_closure hz) (hP z hz)).symm
  have hle := ((coreRestriction_energy hc hm hM hn hE V ell hscale F).trans heq).trans_le
    (setIntegral_mono_set (gradientEnergy_integrable hc hm hM hn hE ell F)
      (Eventually.of_forall fun z => mul_nonneg (density_pos E c m ell z).le (sq_nonneg _))
      (Eventually.of_forall (core_subset_domain hm)))
  have hdiv := (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hle)
  refine hdiv.trans_eq ?_
  rw [probability_integral]
  field_simp [(normalization_pos hc hm hM hn hE ell).ne', ha.ne']

end HotSpots.Wing
