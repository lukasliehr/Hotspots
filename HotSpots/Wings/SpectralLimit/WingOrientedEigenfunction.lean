import HotSpots.Wings.SpectralLimit.SymmetricFirstOrientation
import HotSpots.Wings.SpectralLimit.WingEventualOddness

/-! Probability-unit first wing eigenfunctions with the actual strict positive and negative half signs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem domain_eq_symmetric (n : ℕ) (m : ℝ) :
    Wing.domain n m = slab (-(4 + length m)) (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)) := by
  unfold Wing.domain
  congr 1
  ring

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z)

include he in
theorem weight_symmetry (ell : ℝ) :
    (fun z => (weight hc hm hM hn hE ell).density (reflection n z)) =ᵐ[volume.restrict (Wing.domain n m)]
      (weight hc hm hM hn hE ell).density := by
  filter_upwards [weight_density hc hm hM hn hE ell,
    (domain_reflection_preserving n m).quasiMeasurePreserving.ae_eq (weight_density hc hm hM hn hE ell)] with z hz hr
  apply NNReal.coe_injective
  change ((weight hc hm hM hn hE ell).density (reflection n z) : ℝ) = density E c m ell (reflection n z) at hr
  exact hr.trans ((density_even he c m ell z).trans hz.symm)

theorem firstValue_le_eigen (ell : ℝ) {ν : ℝ} (hν : 0 < ν)
    {F : graph (weight hc hm hM hn hE ell)} (hF : IsFormEigenfunction (weight hc hm hM hn hE ell) ν F) :
    firstValue hc hm hM hn hE ell ≤ ν :=
  convexSpectrum_first_le (weight hc hm hM hn hE ell) (Nat.succ_pos n) (Wing.domain_open n m)
    (Wing.domain_bounded n m) (slab_convex (convex_ball 0 _)) (Wing.domain_nonempty hn hm) hν
    ((isEigenfunction_iff _).mpr ⟨F, hF, EventuallyEq.rfl⟩)

theorem oriented_first_exists (ell : ℝ)
    (hodd : ∀ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F →
      reflectGraph hc hm hM hn hE he ell F = -F) :
    ∃ F : graph (weight hc hm hM hn hE ell),
      IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) F ∧
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) = 1 ∧
      (∀ᵐ z ∂volume.restrict (Cylinder.domain (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
        0 < scalarMap (weight hc hm hM hn hE ell) F z) ∧
      (∀ᵐ z ∂volume.restrict (slab (-(4 + length m)) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
        scalarMap (weight hc hm hM hn hE ell) F z < 0) := by
  obtain ⟨F, hF, _⟩ := probability_unit_first_exists hc hm hM hn hE ell
  have hFo : (fun z => scalarMap (weight hc hm hM hn hE ell) F (reflection n z)) =ᵐ[(weight hc hm hM hn hE ell).measure]
      (fun z => -scalarMap (weight hc hm hM hn hE ell) F z) := by
    have hr := reflectGraph_scalar hc hm hM hn hE he ell F
    rw [hodd F hF, map_neg] at hr
    exact hr.symm.trans (Lp.coeFn_neg _)
  have hA : 0 < 4 + length m := by linarith [length_pos hm]
  exact symmetric_first_oriented hA isOpen_ball isBounded_ball (convex_ball 0 _)
    (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) (domain_eq_symmetric n m) (weight hc hm hM hn hE ell)
    (open_domain_measure_ne_zero (Wing.domain_open n m) (Wing.domain_nonempty hn hm))
    (weight_symmetry hc hm hM hn hE he ell) (fun ν hν F hF => firstValue_le_eigen hc hm hM hn hE ell hν hF) hF hFo

end HotSpots.Wing
