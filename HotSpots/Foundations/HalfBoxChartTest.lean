import HotSpots.Foundations.ChartSupportedTest
import HotSpots.Foundations.GraphShearInverse
import HotSpots.Foundations.CoordinateBoxes

/-! Literal half-box tests may meet the flat face. Their support only needs
to stay inside the full chart box, so there is no physical zero-trace condition. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.GraphShear
variable {n : ℕ} {R : ℝ} {D K : Set (Space (n + 1))} {γ : Space n → ℝ}

theorem halfBox_test_admissible (hγ : ContDiff ℝ ∞ γ)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (Rectangles.halfBox n R) f G)
    (hUD : (homeomorph hγ.continuous).symm ⁻¹' Rectangles.halfBox n R ⊆ D)
    (hcover : D ∩ ((homeomorph hγ.continuous).symm ⁻¹' Rectangles.fullBox (n + 1) R) ⊆
      (homeomorph hγ.continuous).symm ⁻¹' Rectangles.halfBox n R)
    (hK : IsCompact K) (hKbox : K ⊆ Rectangles.fullBox (n + 1) R)
    (hz : ∀ᵐ x ∂volume.restrict (Rectangles.halfBox n R), x ∉ K → f x = 0) :
    HasH1Gradient D
      (((homeomorph hγ.continuous).symm ⁻¹' Rectangles.halfBox n R).indicator
        (f ∘ (homeomorph hγ.continuous).symm))
      (((homeomorph hγ.continuous).symm ⁻¹' Rectangles.halfBox n R).indicator
        (fun x => VolumePullback.field (homeomorph hγ.continuous).symm x
          (G ((homeomorph hγ.continuous).symm x)))) :=
  ChartTest.admissible (homeomorph hγ.continuous) (inverse_smooth hγ)
    (inverse_preserving hγ.continuous) (Rectangles.halfBox_open n R) (Rectangles.halfBox_bounded n R) hf
    (Rectangles.box_open _ _) (Rectangles.box_bounded _ _) hUD hcover hK hKbox hz

end HotSpots.GraphShear
