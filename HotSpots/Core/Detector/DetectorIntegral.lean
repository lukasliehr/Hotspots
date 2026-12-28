import HotSpots.Core.Detector.DetectorClipping
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Change of variables for the reflected detector, including integrability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Detector

theorem weighted_integrable {w p : ℝ → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hp : Continuous p) :
    Integrable (fun u => w u * p u) :=
  (hw.mul hp).integrable_of_hasCompactSupport (hc.mul_right)

theorem outer_integral {w p : ℝ → ℝ} {α : ℝ} (hα : 0 < α) :
    (∫ r, w (α * (r - 1)) * p r) =
      α⁻¹ * ∫ u, w u * p (1 + u / α) := by
  let g : ℝ → ℝ := fun u => w u * p (1 + u / α)
  have he (r : ℝ) : w (α * (r - 1)) * p r = g (α * (r - 1)) := by
    dsimp [g]
    congr 2
    field_simp
    ring
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun r => g (α * r)) 1,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hα), smul_eq_mul]

theorem outer_integrable {w p : ℝ → ℝ} {α : ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hp : Continuous p) (hα : 0 < α) :
    Integrable (fun r => w (α * (r - 1)) * p r) := by
  have hg : Integrable (fun u => w u * p (1 + u / α)) :=
    weighted_integrable hw hc (by fun_prop)
  have hh := (hg.comp_mul_left' hα.ne').comp_sub_right 1
  convert hh using 1
  ext r
  congr 2
  field_simp
  ring

theorem inner_integral (w p : ℝ → ℝ) :
    (∫ r, w (1 - r) * p r) = ∫ u, w u * p (1 - u) := by
  have he (r : ℝ) : w (1 - r) * p r =
      (fun u => w u * p (1 - u)) (1 - r) := by simp
  simp_rw [he]
  exact integral_sub_left_eq_self (fun u : ℝ => w u * p (1 - u)) volume (1 : ℝ)

theorem inner_integrable {w p : ℝ → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hp : Continuous p) :
    Integrable (fun r => w (1 - r) * p r) := by
  have hg : Integrable (fun u => w u * p (1 - u)) :=
    weighted_integrable hw hc (by fun_prop)
  simpa using hg.comp_sub_left 1

theorem clipped_integral {w p : ℝ → ℝ} {a α : ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hp : Continuous p)
    (hs : tsupport w ⊆ Ioo (0 : ℝ) a) (ha : a < 1 / 2) (hα : 0 < α) :
    (∫ r, antisymmetric w (Clipping.scalar α r) * p r) =
      ∫ u, w u * (α⁻¹ * p (1 + u / α) - p (1 - u)) := by
  simp_rw [antisymmetric_clip_identity hs ha hα.le, sub_mul]
  rw [integral_sub (outer_integrable hw hc hp hα) (inner_integrable hw hc hp),
    outer_integral hα, inner_integral]
  have h₁ : Integrable (fun u => w u * p (1 + u / α)) :=
    weighted_integrable hw hc (by fun_prop)
  have h₂ : Integrable (fun u => w u * p (1 - u)) :=
    weighted_integrable hw hc (by fun_prop)
  calc
    _ = ∫ u, α⁻¹ * (w u * p (1 + u / α)) - w u * p (1 - u) := by
      rw [integral_sub (h₁.const_mul _) h₂, integral_const_mul]
    _ = _ := by apply integral_congr_ae; filter_upwards [] with u; ring

theorem reflected_integral {w p : ℝ → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hp : Continuous p) :
    (∫ r, antisymmetric w r * p r) =
      ∫ u, w u * (p (1 + u) - p (1 - u)) := by
  unfold antisymmetric
  simp_rw [sub_mul]
  have h₁ : Integrable (fun r => w (r - 1) * p r) := by
    simpa using outer_integrable hw hc hp (by norm_num : (0 : ℝ) < 1)
  rw [integral_sub h₁ (inner_integrable hw hc hp), inner_integral]
  have he : (∫ r, w (r - 1) * p r) = ∫ u, w u * p (1 + u) := by
    simpa using (outer_integral (w := w) (p := p) (by norm_num : (0 : ℝ) < 1))
  rw [he]
  have h₃ : Integrable (fun u => w u * p (1 + u)) :=
    weighted_integrable hw hc (by fun_prop)
  have h₄ : Integrable (fun u => w u * p (1 - u)) :=
    weighted_integrable hw hc (by fun_prop)
  rw [← integral_sub h₃ h₄]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

end HotSpots.Detector
