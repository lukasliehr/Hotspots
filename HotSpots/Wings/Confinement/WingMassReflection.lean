import HotSpots.Wings.Confinement.WingMassTraces
import HotSpots.Wings.Confinement.WingReflection
import HotSpots.Wings.Confinement.SymmetricSlabTrace

/-! Reflection exchanges the actual core traces, wing masses, and axial energies. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem right_reflection_integral {n : ℕ} (m : ℝ) (f : Space (n + 1) → ℝ) :
    (∫ z in rightDomain n m, f (reflection n z)) = ∫ z in leftDomain n m, f z := by
  have h := (reflection_slab_preserving (4 : ℝ) (4 + length m)
    (ball (0 : Space n) (2 * Real.sqrt n))).integral_comp
    (reflection n).toHomeomorph.measurableEmbedding (fun z => f (reflection n z))
  simpa only [reflection_involutive, rightDomain, leftDomain, neg_add, sub_eq_add_neg] using h.symm

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z) (ell : ℝ)

theorem reflectGraph_gradient (F : graph (weight hc hm hM hn hE ell)) :
    gradientMap (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell F)
      =ᵐ[(weight hc hm hM hn hE ell).measure]
        (fun z => reflection n (gradientMap (weight hc hm hM hn hE ell) F (reflection n z))) := by
  simpa only [reflection_symm, reflectGraph] using WeightedSobolev.orthogonal_gradient (reflection n) _ _
    (reflection_domain n m) (weight_reflection_preserving hc hm hM hn hE he ell) F

theorem coreGraph_reflect (F : graph (weight hc hm hM hn hE ell)) :
    coreGraph hc hm hM hn hE ell (reflectGraph hc hm hM hn hE he ell F) =
      graphReflection 4 (ball (0 : Space n) (2 * Real.sqrt n)) (coreGraph hc hm hM hn hE ell F) := by
  let W := weight hc hm hM hn hE ell
  have h1 := (coreGraph_scalar hc hm hM hn hE ell (reflectGraph hc hm hM hn hE he ell F)).trans
    (ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
      (W.ae_iff.mp (reflectGraph_scalar hc hm hM hn hE he ell F)))
  have h2 := (graphReflection_scalar 4 (ball (0 : Space n) (2 * Real.sqrt n))
    (coreGraph hc hm hM hn hE ell F)).trans
      ((reflection_preserving 4 (ball (0 : Space n) (2 * Real.sqrt n))).quasiMeasurePreserving.ae_eq
        (coreGraph_scalar hc hm hM hn hE ell F))
  exact Sobolev.scalarMap_injective (slab_open isOpen_ball) (Lp.ext (h1.trans h2.symm))

theorem coreTrace_reflect (right : Bool) (F : graph (weight hc hm hM hn hE ell)) :
    coreTrace hc hm hM hn hE ell right (reflectGraph hc hm hM hn hE he ell F) =
      coreTrace hc hm hM hn hE ell (!right) F := by
  exact (congrArg (slabTrace (by norm_num : (-4 : ℝ) < 4) isOpen_ball isBounded_ball
    (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) right)
    (coreGraph_reflect hc hm hM hn hE he ell F)).trans
    (slabTrace_graphReflection (by norm_num : (0 : ℝ) < 4) isOpen_ball isBounded_ball
      (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) right (coreGraph hc hm hM hn hE ell F))

theorem attachingMass_reflect (F : graph (weight hc hm hM hn hE ell)) :
    attachingMass hc hm hM hn hE ell true (reflectGraph hc hm hM hn hE he ell F) =
      attachingMass hc hm hM hn hE ell false F := by
  unfold attachingMass
  rw [coreTrace_reflect]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have hEeq := he (point n (4, y))
  simp only [reflection_point] at hEeq
  change Real.exp (-E (point n (4, y))) * _ = Real.exp (-E (point n (-4, y))) * _
  rw [hEeq]
  rfl

theorem right_mass_reflect (F : graph (weight hc hm hM hn hE ell)) :
    (∫ z in rightDomain n m, density E c m ell z *
      scalarMap (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell F) z ^ 2) =
    ∫ z in leftDomain n m, density E c m ell z * scalarMap (weight hc hm hM hn hE ell) F z ^ 2 := by
  let W := weight hc hm hM hn hE ell
  calc
    _ = ∫ z in rightDomain n m, density E c m ell (reflection n z) * scalarMap W F (reflection n z) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (right_subset_domain hm)
        (W.ae_iff.mp (reflectGraph_scalar hc hm hM hn hE he ell F))] with z hz
      rw [density_even he]
      exact congrArg (fun f : ℝ => density E c m ell z * f ^ 2) hz
    _ = _ := right_reflection_integral m (fun z => density E c m ell z * scalarMap W F z ^ 2)

theorem right_axial_energy_reflect (F : graph (weight hc hm hM hn hE ell)) :
    (∫ z in rightDomain n m, density E c m ell z *
      axial n (gradientMap (weight hc hm hM hn hE ell) (reflectGraph hc hm hM hn hE he ell F) z) ^ 2) =
    ∫ z in leftDomain n m, density E c m ell z * axial n (gradientMap (weight hc hm hM hn hE ell) F z) ^ 2 := by
  let W := weight hc hm hM hn hE ell
  calc
    _ = ∫ z in rightDomain n m, density E c m ell (reflection n z) * axial n (gradientMap W F (reflection n z)) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (right_subset_domain hm)
        (W.ae_iff.mp (reflectGraph_gradient hc hm hM hn hE he ell F))] with z hz
      rw [density_even he]
      change density E c m ell z * axial n (gradientMap W (reflectGraph hc hm hM hn hE he ell F) z) ^ 2 = _
      rw [hz, axial_reflection, neg_sq]
    _ = _ := right_reflection_integral m (fun z => density E c m ell z * axial n (gradientMap W F z) ^ 2)

end HotSpots.Wing
