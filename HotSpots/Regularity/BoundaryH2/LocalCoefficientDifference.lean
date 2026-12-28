import HotSpots.Regularity.BoundaryH2.RawWeakDifference
import HotSpots.Regularity.BoundaryH2.HalfSpaceGeometry
import Mathlib.Analysis.Calculus.MeanValue

/-! The coefficient difference bound follows from the actual C1 derivative
bound on the convex half box. No extension of the coefficients is assumed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakDifference
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D S : Set (Space d)} {f g : Space d → E}

theorem raw_congr_on (v : Space d) (h : ℝ) (hSD : S ⊆ D)
    (hshift : S ⊆ Translation.domain (h • v) D) (he : f =ᵐ[volume.restrict D] g) :
    raw v h f =ᵐ[volume.restrict S] raw v h g := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSD he,
    ae_restrict_of_ae_restrict_of_subset hshift (Translation.congr_ae (h • v) he)] with x hx hy
  simp only [raw, hx, hy]

theorem raw_memLp_on (v : Space d) (h : ℝ) (hSD : S ⊆ D)
    (hshift : S ⊆ Translation.domain (h • v) D) (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (raw v h f) 2 (volume.restrict S) :=
  (((hf.comp_measurePreserving (Translation.preserving (h • v) D)).mono_measure
      (Measure.restrict_mono_set volume hshift)).sub
    (hf.mono_measure (Measure.restrict_mono_set volume hSD))).const_smul h⁻¹

theorem raw_norm_le (ho : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ 1 f D)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ D, ‖fderiv ℝ f x‖ ≤ C)
    (v : Space d) (h : ℝ) {x : Space d} (hx : x ∈ D) (hy : x + h • v ∈ D) :
    ‖raw v h f x‖ ≤ C * ‖v‖ := by
  by_cases hh : h = 0
  · simp only [hh, raw, inv_zero, zero_smul, norm_zero]
    positivity
  · have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((hf.differentiableOn (by norm_num)) y hy).differentiableAt (ho.mem_nhds hy))
      hb hc hx hy
    have hhn : |h| ≠ 0 := abs_ne_zero.mpr hh
    calc
      ‖raw v h f x‖ = |h|⁻¹ * ‖f (x + h • v) - f x‖ := by
        rw [raw, norm_smul, Real.norm_eq_abs, abs_inv]
      _ ≤ |h|⁻¹ * (C * ‖(x + h • v) - x‖) :=
        mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (abs_nonneg h))
      _ = C * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        field_simp

end HotSpots.WeakDifference
