import HotSpots.Regularity.BoundaryH2.InteriorGeometry
import HotSpots.Regularity.BoundaryH2.HalfSpaceDifferenceBound

/-! The actual whole-space quotient estimate in every coordinate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

theorem wholeSpace_raw_size_le {s h : ℝ} (hs : 0 < s) (hh : h ≠ 0)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (wholeSpace n) f G)
    (hz : ∀ᵐ x ∂volume.restrict (wholeSpace n), x ∉ fullBox (n + 1) s → f x = 0)
    (a : Fin (n + 1)) :
    L2Raw.size (volume.restrict (wholeSpace n)) (WeakDifference.raw (EuclideanSpace.single a 1) h f) ≤
      L2Raw.size (volume.restrict (wholeSpace n)) G := by
  let r := s + |h| + 1
  let R := r + |h| + 1
  have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg h]
  have hR : 0 < R := by dsimp [R]; linarith [abs_nonneg h]
  have hsr : s + |h| < r := by dsimp [r]; linarith
  have hrR : r + |h| < R := by dsimp [R]; linarith
  have hzraw := WeakDifference.ae_zero_off (EuclideanSpace.single a 1) h
    (by rw [wholeSpace_shift a h]) hz
  have hsupport : ∀ᵐ x ∂volume.restrict (wholeSpace n),
      x ∉ interiorBox n r → WeakDifference.raw (EuclideanSpace.single a 1) h f x = 0 := by
    filter_upwards [hzraw, ae_restrict_mem (wholeSpace_open n).measurableSet] with x hx hm
    intro hn
    apply hx
    intro he
    apply hn
    rw [interiorBox_eq_wholeSpace_inter hr]
    exact ⟨hm, shift_support_subset hsr a he⟩
  rw [L2Raw.supported_size (interiorBox_open n r).measurableSet (interiorBox_subset_wholeSpace hr)
    (InvariantDifference.raw_memLp (EuclideanSpace.single a 1) (wholeSpace_shift a) h hf.1) hsupport]
  exact (fullBox_raw_size_le hr hrR hh (hf.restrict (interiorBox_subset_wholeSpace hR)) a).trans
    (L2Raw.restrict_size_le (interiorBox_subset_wholeSpace hR) hf.2.1)


end HotSpots.Rectangles
