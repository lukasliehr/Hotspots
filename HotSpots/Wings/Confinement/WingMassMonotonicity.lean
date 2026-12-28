import HotSpots.Wings.Confinement.WingMassEnergy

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

theorem scalarMass_nonneg (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (U : Set (Space (n + 1))) :
    0 ≤ scalarMass hc hm hM hn hE ell F U :=
  integral_nonneg fun z => mul_nonneg (density_pos E c m ell z).le (sq_nonneg _)

theorem scalarMass_le_full (ell : ℝ) (F : graph (weight hc hm hM hn hE ell))
    {U : Set (Space (n + 1))} (hU : U ⊆ domain n m) :
    scalarMass hc hm hM hn hE ell F U ≤ scalarMass hc hm hM hn hE ell F (domain n m) :=
  setIntegral_mono_set (scalarMass_integrable hc hm hM hn hE ell F)
    (Eventually.of_forall fun z => mul_nonneg (density_pos E c m ell z).le (sq_nonneg _)) (Eventually.of_forall hU)

theorem gradientEnergy_integrable (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    IntegrableOn (fun z => density E c m ell z * ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2) (domain n m) :=
  ((weight hc hm hM hn hE ell).integrable_real_density_iff (weight_density hc hm hM hn hE ell) _).mp
    (Lp.memLp (gradientMap _ F)).norm.integrable_sq

theorem axialEnergy_le_full_gradient (ell : ℝ) (F : graph (weight hc hm hM hn hE ell))
    {U : Set (Space (n + 1))} (hU : U ⊆ domain n m) :
    axialEnergyOn hc hm hM hn hE ell F U ≤ gradientEnergyOn hc hm hM hn hE ell F (domain n m) := by
  calc
    _ ≤ ∫ z in domain n m, density E c m ell z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2 :=
      setIntegral_mono_set (axialEnergy_integrable hc hm hM hn hE ell F)
        (Eventually.of_forall fun z => mul_nonneg (density_pos E c m ell z).le (sq_nonneg _)) (Eventually.of_forall hU)
    _ ≤ _ := integral_mono_ae (axialEnergy_integrable hc hm hM hn hE ell F)
      (gradientEnergy_integrable hc hm hM hn hE ell F) (Eventually.of_forall fun z => by
        apply mul_le_mul_of_nonneg_left _ (density_pos E c m ell z).le
        have h := pow_le_pow_left₀ (norm_nonneg _) (axial_norm_le n (gradientMap (weight hc hm hM hn hE ell) F z)) 2
        simpa only [Real.norm_eq_abs, sq_abs] using h)

theorem traceMass_le_full (ell : ℝ) {wm wp : ℝ} (hwm : 0 < wm)
    (hbounds : ∀ z ∈ closure (CorePotential.core n), wm ≤ coreDensity E z ∧ coreDensity E z ≤ wp)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (F : graph (weight hc hm hM hn hE ell)) :
    traceMass hc hm hM hn hE ell F ≤ (wp / wm) *
      ((2 / 4 : ℝ) * scalarMass hc hm hM hn hE ell F (domain n m) +
        (8 * 4 : ℝ) * gradientEnergyOn hc hm hM hn hE ell F (domain n m)) := by
  have heq (f : Space (n + 1) → ℝ) :
      (∫ z in CorePotential.core n, coreDensity E z * f z) = ∫ z in CorePotential.core n, density E c m ell z * f z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (slab_open isOpen_ball).measurableSet] with z hz
    exact congrArg (fun w : ℝ => w * f z) (density_core c m ell (subset_closure hz) (hP _ (subset_closure hz))).symm
  have hwp : 0 ≤ wp := by
    obtain ⟨z, hz⟩ := slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn) : (ball (0 : Space n) (2 * Real.sqrt n)).Nonempty)
    exact (Real.exp_pos _).le.trans (hbounds z (subset_closure hz)).2
  have h := core_trace_bound hc hm hM hn hE ell hwm hbounds F
  rw [heq (fun z => scalarMap _ F z ^ 2), heq (fun z => axial n (gradientMap _ F z) ^ 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (scalarMass_le_full hc hm hM hn hE ell F (core_subset_domain hm)) (by norm_num))
      (mul_le_mul_of_nonneg_left (axialEnergy_le_full_gradient hc hm hM hn hE ell F (core_subset_domain hm)) (by norm_num)))
    (div_nonneg hwp hwm.le))

end HotSpots.Wing
