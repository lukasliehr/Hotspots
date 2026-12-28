import HotSpots.Regularity.Extension.SmoothWeakArray
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! A compact smooth function is bounded by integrating an actual coordinate
derivative. This is the scalar fundamental theorem, used one coordinate at a time. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace HotSpots.CoordinateFTC
variable {d : ℕ}

def piFun (φ : SmoothWeakArray.Test d) : (Fin d → ℝ) → ℝ := fun x => φ (WithLp.toLp 2 x)

theorem piFun_contDiff (φ : SmoothWeakArray.Test d) : ContDiff ℝ ∞ (piFun φ) :=
  φ.smooth.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.contDiff

theorem piFun_compact (φ : SmoothWeakArray.Test d) : HasCompactSupport (piFun φ) :=
  φ.compact.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph

theorem deriv_piLine (φ : SmoothWeakArray.Test d) (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    deriv (piFun φ ∘ Function.update x i) s =
      piFun (φ.direction (EuclideanSpace.single i 1)) (Function.update x i s) := by
  rw [fderiv_comp_deriv s ((piFun_contDiff φ).differentiable (by simp)).differentiableAt
    (hasDerivAt_update x i s).differentiableAt, deriv_update]
  change fderiv ℝ (φ ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap)
    (Function.update x i s) (Pi.single i 1) = _
  rw [fderiv_comp (Function.update x i s) (φ.smooth.differentiable (by simp)).differentiableAt
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  rfl

theorem coordinate_bound (φ : SmoothWeakArray.Test d) (x : Fin d → ℝ) (i : Fin d) :
    ‖piFun φ x‖ₑ ≤ ∫⁻ s : ℝ, ‖piFun (φ.direction (EuclideanSpace.single i 1)) (Function.update x i s)‖ₑ := by
  have hf : ContDiff ℝ 1 (piFun φ ∘ Function.update x i) :=
    ((piFun_contDiff φ).of_le (by simp)).comp (contDiff_update 1 x i)
  have hc : HasCompactSupport (piFun φ ∘ Function.update x i) :=
    (piFun_compact φ).comp_isClosedEmbedding (isClosedEmbedding_update x i)
  calc
    _ ≤ ∫⁻ s in Iic (x i), ‖deriv (piFun φ ∘ Function.update x i) s‖ₑ := by
      simpa only [Function.comp_apply, Function.update_eq_self] using
        HasCompactSupport.enorm_le_lintegral_Ici_deriv hf hc (x i)
    _ ≤ ∫⁻ s : ℝ, ‖deriv (piFun φ ∘ Function.update x i) s‖ₑ :=
      lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    _ = _ := lintegral_congr fun s => by rw [deriv_piLine]

end HotSpots.CoordinateFTC
