import HotSpots.Regularity.BoundaryH2.WeakPartialC1Multiplier
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The reciprocal of an actual positive C1 coefficient has controlled
value and gradient. This is used only after recovering the normal flux. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedC1
variable {d : ℕ} {D : Set (Space d)} {η : Space d → ℝ} {κ B : ℝ}

theorem reciprocal_bound (hκ : 0 < κ) {x : Space d} (hx : κ ≤ η x) : ‖(η x)⁻¹‖ ≤ κ⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hκ.trans_le hx))]
  simpa only [one_div] using one_div_le_one_div_of_le hκ hx

theorem gradient_reciprocal {x : Space d} (hη : DifferentiableAt ℝ η x) (hx : η x ≠ 0) :
    gradient (fun y => (η y)⁻¹) x = (-(η x ^ 2)⁻¹) • gradient η x := by
  have hh := (hasDerivAt_inv hx).comp_hasFDerivAt x hη.hasFDerivAt
  have he := hh.fderiv
  simp only [Function.comp_def] at he
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, he, real_inner_smul_left, inner_gradient_left]
  rfl

theorem reciprocal_gradient_bound (ho : IsOpen D) (hη : ContDiffOn ℝ 1 η D)
    (hκ : 0 < κ) {x : Space d} (hx : x ∈ D) (hl : κ ≤ η x)
    (hb : ‖gradient η x‖ ≤ B) :
    ‖gradient (fun y => (η y)⁻¹) x‖ ≤ (κ⁻¹) ^ 2 * B := by
  have hp : 0 < η x := hκ.trans_le hl
  rw [gradient_reciprocal ((hη.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx)) hp.ne',
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp)), inv_pow]
  have hi : (η x)⁻¹ ≤ κ⁻¹ := by simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] using reciprocal_bound hκ hl
  simpa only [inv_pow] using mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi 2) hb
    (norm_nonneg (gradient η x)) (sq_nonneg κ⁻¹)

theorem reciprocal_regular (hη : ContDiffOn ℝ 1 η D) (hκ : 0 < κ)
    (hl : ∀ x ∈ D, κ ≤ η x) : ContDiffOn ℝ 1 (fun x => (η x)⁻¹) D :=
  hη.inv (fun x hx => (hκ.trans_le (hl x hx)).ne')

end HotSpots.BoundedC1
