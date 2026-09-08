import HotSpots.Foundations.L2RawEstimates
import HotSpots.Foundations.SobolevNormFormula

/-! The raw scalar and gradient L2 norms are bounded by the original H1 norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Raw
variable {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem h1_norm_sq (h : HasH1Gradient D f G) :
    ‖Sobolev.ofHasH1Gradient h‖ ^ 2 = size (volume.restrict D) f ^ 2 + size (volume.restrict D) G ^ 2 := by
  rw [Sobolev.norm_ofHasH1Gradient_sq, size_sq h.1, size_sq h.2.1]

theorem scalar_size_le_h1 (h : HasH1Gradient D f G) :
    size (volume.restrict D) f ≤ ‖Sobolev.ofHasH1Gradient h‖ := by
  have he := h1_norm_sq h
  nlinarith only [he, sq_nonneg (size (volume.restrict D) G), size_nonneg (μ := volume.restrict D) f,
    norm_nonneg (Sobolev.ofHasH1Gradient h)]

theorem gradient_size_le_h1 (h : HasH1Gradient D f G) :
    size (volume.restrict D) G ≤ ‖Sobolev.ofHasH1Gradient h‖ := by
  have he := h1_norm_sq h
  nlinarith only [he, sq_nonneg (size (volume.restrict D) f), size_nonneg (μ := volume.restrict D) G,
    norm_nonneg (Sobolev.ofHasH1Gradient h)]

end HotSpots.L2Raw
