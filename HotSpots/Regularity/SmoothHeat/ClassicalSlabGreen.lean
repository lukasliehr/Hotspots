import HotSpots.Regularity.SmoothHeat.ClassicalNeumannRepresentative
import HotSpots.Sobolev.Cylinder.SlabAxialGreen

/-! Rectangular fiber integration by parts with the actual classical
boundary values. The transverse dimension is allowed to be zero. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder

theorem slab_axial_green_classical {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty)
    {f φ : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    (∫ z in slab a b B, fderiv ℝ f z (axis n) * φ z) =
      (∫ y in B, f (point n (b, y)) * φ (point n (b, y))) -
      (∫ y in B, f (point n (a, y)) * φ (point n (a, y))) -
      ∫ z in slab a b B, f z * fderiv ℝ φ z (axis n) := by
  have hw := bounded_contDiff_hasH1Gradient (D := slab a b B) (slab_open ho) (slab_bounded hb) hf
  have he := slab_axial_green_weak hab ho hb hc hn hw hφ hcompact
  have ht (right : Bool) := slabTrace_of_continuous_rep hab ho hb hc hn right
    (Sobolev.ofHasH1Gradient hw) hf.continuous.continuousOn
    (Sobolev.scalar_ofHasH1Gradient hw)
  have hl : (∫ y in B, slabTrace hab ho hb hc hn false
      (Sobolev.ofHasH1Gradient hw) y * φ (point n (a, y))) =
        ∫ y in B, f (point n (a, y)) * φ (point n (a, y)) := by
    apply integral_congr_ae
    exact (ht false).mul EventuallyEq.rfl
  have hr : (∫ y in B, slabTrace hab ho hb hc hn true
      (Sobolev.ofHasH1Gradient hw) y * φ (point n (b, y))) =
        ∫ y in B, f (point n (b, y)) * φ (point n (b, y)) := by
    apply integral_congr_ae
    exact (ht true).mul EventuallyEq.rfl
  rw [hl, hr] at he
  simpa only [← inner_axis, inner_gradient_left] using! he

end HotSpots.Cylinder
