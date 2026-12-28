import HotSpots.Regularity.DifferenceQuotients.LocalSmoothCoefficient
import HotSpots.Regularity.Elliptic.WeightedNeumannEquation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A weight smooth and positive near a compact set has an actual global
smooth positive extension: extend its logarithm and exponentiate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d : ℕ}

theorem positive_smooth_weight_extension {K O : Set (Space d)} {w : Space d → ℝ}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hw : ContDiffOn ℝ ∞ w O) (hp : ∀ x ∈ O, 0 < w x) :
    ∃ W : Space d → ℝ, ContDiff ℝ ∞ W ∧ (∀ x, 0 < W x) ∧ EqOn W w K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Space d)
  let V := O ∩ Metric.ball 0 R
  have hv : IsOpen V := hO.inter Metric.isOpen_ball
  have hbV : Bornology.IsBounded V := Metric.isBounded_ball.subset inter_subset_right
  have hKV : K ⊆ V := fun x hx => ⟨hKO hx, hR hx⟩
  have hlog : ContDiffOn ℝ ∞ (fun x => Real.log (w x)) V :=
    (hw.mono inter_subset_left).log (fun x hx => (hp x hx.1).ne')
  obtain ⟨F, hF, _, he⟩ := Mollification.exists_smooth_extension hv hbV hK hKV hlog
  exact ⟨fun x => Real.exp (F x), hF.exp, fun x => Real.exp_pos _, fun x hx => by
    change Real.exp (F x) = w x
    rw [he x hx, Real.exp_log (hp x (hKO hx))]⟩

theorem NeumannEquation.congr_weight {D : Set (Space d)} {w v F : Space d → ℝ}
    {Du : Space d → Space d} (h : NeumannEquation D w Du F)
    (he : w =ᵐ[volume.restrict D] v) : NeumannEquation D v Du F := by
  intro φ Dφ hφ
  calc
    _ = ∫ x in D, inner ℝ (w x • Du x) (Dφ x) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    _ = ∫ x in D, (w x * F x) * φ x := h φ Dφ hφ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]

end HotSpots
