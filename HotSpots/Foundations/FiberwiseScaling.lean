import HotSpots.Foundations.PushforwardDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Change of variables for a measurable positive scale depending on the
base point. The Jacobian is proved by real scaling in each fiber. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.MeasureTransport

def fiberScale {α : Type*} (R : α → ℝ) (q : α × ℝ) : α × ℝ := (q.1, R q.1 * q.2)

theorem fiberScale_measurable {α : Type*} [MeasurableSpace α] {R : α → ℝ}
    (hR : Measurable R) : Measurable (fiberScale R) :=
  measurable_fst.prodMk ((hR.comp measurable_fst).mul measurable_snd)

def fiberScaleEquiv {α : Type*} [MeasurableSpace α] {R : α → ℝ}
    (hR : Measurable R) (hne : ∀ x, R x ≠ 0) : α × ℝ ≃ᵐ α × ℝ where
  toFun := fiberScale R
  invFun q := (q.1, (R q.1)⁻¹ * q.2)
  left_inv q := by simp [fiberScale, hne]
  right_inv q := by simp [fiberScale, hne]
  measurable_toFun := fiberScale_measurable hR
  measurable_invFun := measurable_fst.prodMk ((hR.inv.comp measurable_fst).mul measurable_snd)

theorem fiberScale_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {R : α → ℝ} (hR : Measurable R) (hpos : ∀ᵐ x ∂μ, 0 < R x) :
    MeasurePreserving (fiberScale R) ((μ.withDensity (fun x => ENNReal.ofReal (R x))).prod volume)
      (μ.prod volume) := by
  refine ⟨fiberScale_measurable hR, ?_⟩
  ext s hs
  rw [Measure.map_apply (fiberScale_measurable hR) hs,
    Measure.prod_apply ((fiberScale_measurable hR) hs),
    lintegral_withDensity_eq_lintegral_mul _ hR.ennreal_ofReal
      (measurable_measure_prodMk_left ((fiberScale_measurable hR) hs)), Measure.prod_apply hs]
  apply lintegral_congr_ae
  filter_upwards [hpos] with x hx
  have h := congrArg (fun ν : Measure ℝ => ν ((Prod.mk x) ⁻¹' s))
    (Real.smul_map_volume_mul_left (ne_of_gt hx))
  rw [Measure.smul_apply, smul_eq_mul, abs_of_pos hx,
    Measure.map_apply (measurable_const_mul (R x)) (measurable_prodMk_left hs)] at h
  exact h

end HotSpots.MeasureTransport
