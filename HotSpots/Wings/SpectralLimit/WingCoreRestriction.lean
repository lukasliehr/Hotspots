import HotSpots.Wings.Confinement.WingScaledCoreMoments
import HotSpots.Wings.Confinement.WingMassVanishing
import HotSpots.Wings.SpectralLimit.CompactFormSubsequence

/-! Restriction of the actual full graph to a fixed core weight, with exact scaled moments. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.WeightedSobolev

theorem restriction_scalar_norm_sq {d : ℕ} {D U : Set (Space d)}
    (W : Weight D) (V : Weight U) (hUD : U ⊆ D) (F : graph W) :
    ‖scalarMap V (restrictTo W V hUD F)‖ ^ 2 = ∫ z, scalarMap W F z ^ 2 ∂V.measure := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [restrictTo_scalar W V hUD F] with z hz
  rw [hz, Real.norm_eq_abs, sq_abs]

theorem restriction_energy {d : ℕ} {D U : Set (Space d)}
    (W : Weight D) (V : Weight U) (hUD : U ⊆ D) (F : graph W) :
    energy V (restrictTo W V hUD F) (restrictTo W V hUD F) = ∫ z, ‖gradientMap W F z‖ ^ 2 ∂V.measure := by
  rw [energy, real_inner_self_eq_norm_sq, BoundedWeight.l2_norm_sq_integral]
  exact integral_congr_ae ((restrictTo_gradient W V hUD F).mono fun z hz => congrArg (fun g => ‖g‖ ^ 2) hz)

end HotSpots.WeightedSobolev

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

def coreRestriction (ell : ℝ) : graph (weight hc hm hM hn hE ell) →L[ℝ] graph V :=
  restrictTo (weight hc hm hM hn hE ell) V (core_subset_domain hm)

theorem coreRestriction_square (ell : ℝ) {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (F : graph (weight hc hm hM hn hE ell)) :
    a * ‖scalarMap V (coreRestriction hc hm hM hn hE V ell F)‖ ^ 2 =
      ∫ z in CorePotential.core n, coreDensity E z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2 := by
  exact (congrArg (fun r : ℝ => a * r) (restriction_scalar_norm_sq (weight hc hm hM hn hE ell) V (core_subset_domain hm) F)).trans
    (core_scaled_integral V hscale (fun z => scalarMap (weight hc hm hM hn hE ell) F z ^ 2)).symm

theorem coreRestriction_energy (ell : ℝ) {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (F : graph (weight hc hm hM hn hE ell)) :
    a * energy V (coreRestriction hc hm hM hn hE V ell F) (coreRestriction hc hm hM hn hE V ell F) =
      ∫ z in CorePotential.core n, coreDensity E z * ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2 := by
  exact (congrArg (fun r : ℝ => a * r) (restriction_energy (weight hc hm hM hn hE ell) V (core_subset_domain hm) F)).trans
    (core_scaled_integral V hscale (fun z => ‖gradientMap (weight hc hm hM hn hE ell) F z‖ ^ 2)).symm

theorem coreRestriction_norm_bound (ell : ℝ) {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (F : graph (weight hc hm hM hn hE ell)) :
    ‖coreRestriction hc hm hM hn hE V ell F‖ ^ 2 ≤
      (scalarMass hc hm hM hn hE ell F (domain n m) + gradientEnergyOn hc hm hM hn hE ell F (domain n m)) / a := by
  have heq (f : Space (n + 1) → ℝ) :
      (∫ z in CorePotential.core n, coreDensity E z * f z) = ∫ z in CorePotential.core n, density E c m ell z * f z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (slab_open isOpen_ball).measurableSet] with z hz
    exact congrArg (fun w : ℝ => w * f z) (density_core c m ell (subset_closure hz) (hP z hz)).symm
  have hs := (coreRestriction_square hc hm hM hn hE V ell hscale F).trans (heq _)
  have hg := (coreRestriction_energy hc hm hM hn hE V ell hscale F).trans (heq _)
  have hS := hs.trans_le (scalarMass_le_full hc hm hM hn hE ell F (core_subset_domain hm))
  have hG := hg.trans_le (setIntegral_mono_set (gradientEnergy_integrable hc hm hM hn hE ell F)
    (Eventually.of_forall fun z => mul_nonneg (density_pos E c m ell z).le (sq_nonneg _))
    (Eventually.of_forall (core_subset_domain hm)))
  apply (le_div_iff₀ ha).mpr
  have hnorm : ‖coreRestriction hc hm hM hn hE V ell F‖ ^ 2 =
      ‖scalarMap V (coreRestriction hc hm hM hn hE V ell F)‖ ^ 2 +
        energy V (coreRestriction hc hm hM hn hE V ell F) (coreRestriction hc hm hM hn hE V ell F) := by
    simpa only [real_inner_self_eq_norm_sq] using graph_inner V
      (coreRestriction hc hm hM hn hE V ell F) (coreRestriction hc hm hM hn hE V ell F)
  rw [hnorm]
  calc
    _ = a * ‖scalarMap V (coreRestriction hc hm hM hn hE V ell F)‖ ^ 2 +
        a * energy V (coreRestriction hc hm hM hn hE V ell F) (coreRestriction hc hm hM hn hE V ell F) := by ring
    _ ≤ _ := add_le_add hS hG

end HotSpots.Wing
