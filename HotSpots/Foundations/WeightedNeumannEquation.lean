import HotSpots.Foundations.ChartNeumannTransport
import HotSpots.Foundations.WeightedEigenfunctionBridge
import HotSpots.Foundations.WeightedGraphIdentities

/-! The actual weighted form identity implies the literal full Neumann
identity against every original H1 test, using the exact density relation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)}

theorem NeumannEquation.congr {w F H : Space d → ℝ} {Du G : Space d → Space d}
    (h : NeumannEquation D w Du F) (hDu : Du =ᵐ[volume.restrict D] G)
    (hF : F =ᵐ[volume.restrict D] H) : NeumannEquation D w G H := by
  intro φ Dφ hφ
  calc
    _ = ∫ x in D, inner ℝ (w x • Du x) (Dφ x) := by
      apply integral_congr_ae
      filter_upwards [hDu] with x hx
      rw [hx]
    _ = ∫ x in D, (w x * F x) * φ x := h φ Dφ hφ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      rw [hx]

namespace WeightedSobolev
variable (W : Weight D) {w : Space d → ℝ}

theorem form_equation_neumann (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (u : graph W) (F : ScalarL2 W)
    (heq : ∀ v : graph W, energy W u v = inner ℝ F (scalarMap W v)) :
    NeumannEquation D w (Sobolev.gradientMap D (toBaseGraph W u)) (W.toBase ℝ F) := by
  intro φ Dφ hφ
  let v := ofHasH1Gradient W hφ
  have hv : scalarMap W v =ᵐ[volume.restrict D] φ := W.ae_iff.mp (scalar_ofHasH1Gradient W hφ)
  have hDv : gradientMap W v =ᵐ[volume.restrict D] Dφ := W.ae_iff.mp (gradient_ofHasH1Gradient W hφ)
  have hDu := W.ae_iff.mp (gradient_toBaseGraph_ae W u)
  calc
    _ = energy W u v := by
      rw [energy_density]
      apply integral_congr_ae
      filter_upwards [hdensity, hDu, hDv] with x hw hu hv
      rw [hw, hu, hv, real_inner_smul_left]
    _ = inner ℝ F (scalarMap W v) := heq v
    _ = _ := by
      rw [scalar_inner_integral, W.integral_density]
      apply integral_congr_ae
      filter_upwards [hdensity, W.toBase_ae ℝ F, hv] with x hw hF hφ
      simp only [smul_eq_mul]
      rw [hw, hF, hφ]
      ring

end WeightedSobolev
end HotSpots
