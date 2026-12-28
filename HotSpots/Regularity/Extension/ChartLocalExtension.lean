import HotSpots.Regularity.Extension.ChartCompactExtension

/-! A box array is extended in physical coordinates. The original local data
are the input; no global Sobolev representative is presupposed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {U S : Set (Space d)}

structure ChartExtensionData (U S : Set (Space d)) (m : ℕ) (T : SmoothVolumeChart d) where
  operator : graph U m →L[ℝ] graph (univ : Set (Space d)) m
  support : Set (Space d)
  support_compact : IsCompact support
  agreement : ∀ u, scalarMap univ m (operator u) =ᵐ[volume.restrict (T.homeomorph.symm ⁻¹' S)]
    fun x => scalarMap U m u (T.homeomorph.symm x)
  vanishes : ∀ u, ∀ᵐ x ∂volume.restrict univ, x ∉ support → scalarMap univ m (operator u) x = 0

theorem CompactExtensionData.local_chart (E : CompactExtensionData U S m)
    (T : SmoothVolumeChart d) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) : Nonempty (ChartExtensionData U S m T) := by
  let D := T.homeomorph.symm ⁻¹' U
  have hD : IsOpen D := hU.preimage T.homeomorph.symm.continuous
  have hbD : Bornology.IsBounded D := VolumePullback.preimage_bounded T.homeomorph.symm hbU
  have hUD : U ⊆ T.homeomorph ⁻¹' D := by
    intro x hx
    simpa only [D, mem_preimage, Homeomorph.symm_apply_apply] using hx
  obtain ⟨F⟩ := E.in_chart T hD hbD hU.measurableSet hS (hbU.subset hSU) hSU hUD
  let P : graph U m →L[ℝ] graph D m := T.symm.pullback hU hbU
  refine ⟨⟨F.operator.comp P, F.support, F.support_compact, ?_, fun u => F.vanishes (P u)⟩⟩
  intro u
  filter_upwards [F.agreement (P u), ae_restrict_of_ae_restrict_of_subset (preimage_mono hSU)
    (T.symm.pullback_ae hU hbU u)] with x h₁ h₂
  exact h₁.trans h₂

end HotSpots.WeakArray
