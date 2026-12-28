import HotSpots.Regularity.DifferenceQuotients.IntervalDifferenceQuotient

/-! The AC line formula descends to arbitrary almost-everywhere representatives,
on every measurable set whose two translated endpoints remain in the interval. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.RealLine

theorem add_restrict_preserving (h : ℝ) (S : Set ℝ) :
    MeasurePreserving (fun x => x + h) (volume.restrict ((fun x => x + h) ⁻¹' S))
      (volume.restrict S) := by
  refine ⟨measurable_id.add_const h, ?_⟩
  have he := (Homeomorph.addRight h).toMeasurableEquiv.restrict_map volume S
  change (Measure.map (fun x : ℝ => x + h) volume).restrict S =
    Measure.map (fun x => x + h) (volume.restrict ((fun x => x + h) ⁻¹' S)) at he
  rw [← he, (measurePreserving_add_right volume h).map_eq]

theorem ac_difference_representative {A : ℝ} (hA : 0 ≤ A)
    {F f g : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F 0 A)
    (hFf : F =ᵐ[volume.restrict (Ioo 0 A)] f)
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 A)] g)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    (fun x => (f (x + h) - f x) / h) =ᵐ[volume.restrict J]
      (fun x => ∫ θ in (0 : ℝ)..1, g (x + θ * h)) := by
  have hs := (add_restrict_preserving h (Ioo 0 A)).quasiMeasurePreserving.ae_eq hFf
  have hs' := hs.filter_mono (ae_mono (Measure.restrict_mono_set volume hshift))
  have hf' := hFf.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
  filter_upwards [hf', hs', ae_restrict_mem hJ] with x hx hxh hj
  simp only [Function.comp_def] at hxh
  rw [← hx, ← hxh]
  exact ac_difference_average hA hF hd hh (Ioo_subset_Icc_self (hsub hj))
    (Ioo_subset_Icc_self (hshift hj))

end HotSpots.RealLine
