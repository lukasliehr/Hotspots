import HotSpots.Wings.SpectralLimit.WingOrientedEigenfunction
import HotSpots.Wings.SpectralLimit.CylinderSignedPairing

/-! The actual oriented wing eigenfunction has positive correlation with the oriented core ground. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

theorem core_pairing_positive (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (u : graph V)
    (hFp : ∀ᵐ z ∂volume.restrict (Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
      0 < scalarMap (weight hc hm hM hn hE ell) F z)
    (hFm : ∀ᵐ z ∂volume.restrict (slab (-(4 + length m)) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
      scalarMap (weight hc hm hM hn hE ell) F z < 0)
    (hup : ∀ᵐ z ∂volume.restrict (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n))), 0 < scalarMap V u z)
    (hum : ∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))), scalarMap V u z < 0) :
    0 < inner ℝ (scalarMap V (coreRestriction hc hm hM hn hE V ell F)) (scalarMap V u) := by
  have hrep := V.ae_iff.mp (restrictTo_scalar (weight hc hm hM hn hE ell) V (core_subset_domain hm) F)
  have hpossub : Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ CorePotential.core n :=
    slab_mono (by norm_num : (-4 : ℝ) ≤ 0) le_rfl
  have hnegsub : slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ CorePotential.core n :=
    slab_mono le_rfl (by norm_num : (0 : ℝ) ≤ 4)
  have hposfull : Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆
      Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)) :=
    slab_mono le_rfl (by linarith [length_pos hm])
  have hnegfull : slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆
      slab (-(4 + length m)) 0 (ball (0 : Space n) (2 * Real.sqrt n)) :=
    slab_mono (by linarith [length_pos hm]) le_rfl
  apply inner_pos_of_half_signs (by norm_num : (0 : ℝ) < 4) V
    (V.measure_ne_zero (open_domain_measure_ne_zero (slab_open isOpen_ball)
      (slab_nonempty (by norm_num : (-4 : ℝ) < 4) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))))) _ _ ?_ hup ?_ hum
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hpossub hrep,
      ae_restrict_of_ae_restrict_of_subset hposfull hFp] with z hz hpos
    exact hz ▸ hpos
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hnegsub hrep,
      ae_restrict_of_ae_restrict_of_subset hnegfull hFm] with z hz hneg
    exact hz ▸ hneg

end HotSpots.Wing
