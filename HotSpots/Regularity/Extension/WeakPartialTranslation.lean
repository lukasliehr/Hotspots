import HotSpots.Regularity.DifferenceQuotients.WeakPartial
import HotSpots.Sobolev.Cylinder.WeakTranslation

/-! Translation of a single actual weak derivative. This applies to the top
edges of finite arrays without assuming additional unrecorded derivatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {v : Space d} {f g : Space d → ℝ}

theorem translate (hf : HasWeakPartial D v f g) (a : Space d) :
    HasWeakPartial (Translation.domain a D) v (fun x => f (x + a)) (fun x => g (x + a)) := by
  refine ⟨Translation.memLp a hf.1, Translation.memLp a hf.2.1, ?_⟩
  intro ψ
  have hs : tsupport (fun y => ψ (y - a)) ⊆ D := by
    intro y hy
    have ht := ψ.supported (tsupport_comp_subset_preimage ψ (continuous_id.sub continuous_const) hy)
    change y - a + a ∈ D at ht
    simpa only [sub_add_cancel] using ht
  let φ : Sobolev.Test D := ⟨fun y => ψ (y - a), ψ.smooth.comp (contDiff_id.sub contDiff_const),
    ψ.compact.comp_homeomorph (Homeomorph.subRight a), hs⟩
  have hd (y : Space d) : fderiv ℝ φ y v = fderiv ℝ ψ (y - a) v := by
    have h := ((ψ.smooth.differentiable (by simp) (y - a)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const a)).fderiv
    simpa only [φ, Function.comp_def, id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using!
      congrArg (fun L : Space d →L[ℝ] ℝ => L v) h
  have hl : (∫ x in Translation.domain a D, f (x + a) * fderiv ℝ ψ x v) =
      ∫ y in D, f y * fderiv ℝ φ y v := by
    simpa only [hd, add_sub_cancel_right] using
      Translation.integral a D (fun y => f y * fderiv ℝ φ y v)
  have hr : (∫ x in Translation.domain a D, g (x + a) * ψ x) = ∫ y in D, g y * φ y := by
    simpa only [φ, add_sub_cancel_right] using Translation.integral a D (fun y => g y * φ y)
  rw [hl, hr]
  exact hf.2.2 φ

end HotSpots.HasWeakPartial
