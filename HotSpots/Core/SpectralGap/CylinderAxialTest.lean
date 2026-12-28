import HotSpots.Core.SpectralGap.CylinderAxialLift
import HotSpots.Spectrum.Forms.CylinderMixedSpace

/-! The actual zero-left-trace cylinder test, with its exact scalar and gradient representatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B)) {φ g : ℝ → ℝ}
  (hφ : ContinuousOn φ (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
  (hd : ∀ x ∈ Ioo 0 A, HasDerivAt φ (g x) x) (h0 : φ 0 = 0)

def axialTest : mixedSpace hA ho hb hc hn W := by
  let h := axialLift_hasH1Gradient ho hb hφ hg hd
  refine ⟨ofHasH1Gradient W h, ?_⟩
  rw [mem_mixedSpace]
  apply Lp.ext
  have he := weightedTrace_of_continuous_rep hA ho hb hc hn W false
    (ofHasH1Gradient W h) (axialLift_continuousOn_closure hφ) (scalar_ofHasH1Gradient W h)
  refine he.trans ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy
  simpa [axialLift, endpoint, h0] using hy.symm

theorem axialTest_scalar :
    scalarMap W (axialTest hA ho hb hc hn W hφ hg hd h0).val =ᵐ[W.measure] axialLift n φ :=
  scalar_ofHasH1Gradient W (axialLift_hasH1Gradient ho hb hφ hg hd)

theorem axialTest_gradient :
    gradientMap W (axialTest hA ho hb hc hn W hφ hg hd h0).val =ᵐ[W.measure] axialGradient n g :=
  gradient_ofHasH1Gradient W (axialLift_hasH1Gradient ho hb hφ hg hd)

end HotSpots.Cylinder
