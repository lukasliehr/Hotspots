import HotSpots.Core.SpectralGap.CoreMixedReaction

/-! Fubini integrates the actual sectionwise mixed flux equation for measurable drift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

variable {n : ℕ} {A b ε : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

include ho hb in
theorem axial_energy_integrable (u : graph W) :
    Integrable (fun z => slope hA ε (axial n z) * axial n (gradientMap W u z)) W.measure := by
  have hg : MemLp (axialLift n (slope hA ε)) 2 W.measure :=
    W.memLp_iff.mpr (axialLift_memLp ho hb (slope_smooth hA ε).continuousOn)
  exact hg.integrable_mul ((axial n).comp_memLp' (Lp.memLp (gradientMap W u)))

theorem integrated_flux_identity {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
      ConditionalKernel.jointDensity ε a) (u : mixedSpace hA ho hb hc hn W) :
    energy W (test hA ho hb hc hn W ε).val u.val =
      ∫ z, reaction hA ε a z * scalarMap W u.val z ∂W.measure := by
  rw [test_energy, weighted_fubini W hw (axial_energy_integrable hA ho hb W u.val),
    weighted_fubini W hw (reaction_mul_integrable hA ho hb W ε hm ha u.val)]
  apply integral_congr_ae
  filter_upwards [fiber_flux_identity hA ho hb hc hn W ε a u] with y hy
  have hleft : (fun x => ConditionalKernel.jointDensity ε a (point n (x, y)) *
      (slope hA ε (axial n (point n (x, y))) * axial n (gradientMap W u.val (point n (x, y))))) =
      (fun x => ConditionalKernel.gaussianFactor y *
        (axial n (gradientMap W u.val (point n (x, y))) * flux hA ε (a y) x)) := by
    funext x
    simp only [ConditionalKernel.jointDensity, coordinate_point, axial_apply, point_head, flux]
    ring
  have hright : (fun x => ConditionalKernel.jointDensity ε a (point n (x, y)) *
      (reaction hA ε a (point n (x, y)) * scalarMap W u.val (point n (x, y)))) =
      (fun x => ConditionalKernel.gaussianFactor y *
        (scalarMap W u.val (point n (x, y)) *
          (baseline hA ε * profile hA ε x + (a y - 2) * slope hA ε x) *
            IntervalPerturbation.density (a y) ε x)) := by
    funext x
    simp only [ConditionalKernel.jointDensity, reaction, coordinate_point, axial_apply, point_head]
    ring
  simp only [smul_eq_mul]
  rw [hleft, hright, integral_const_mul, integral_const_mul, hy]

end HotSpots.CoreMixed
