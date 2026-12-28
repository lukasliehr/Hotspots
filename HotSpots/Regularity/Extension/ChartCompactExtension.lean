import HotSpots.Regularity.Extension.SmoothVolumeChart
import HotSpots.Regularity.Extension.CompactFiniteExtensionData
import HotSpots.Regularity.Extension.WeakArrayRestrictionOperator
import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Transfer an actual box extension to physical coordinates, using bounded
weak pullback and a fixed cutoff in a full chart neighborhood. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace HotSpots.WeakArray
variable {d m : ℕ} {D U S : Set (Space d)}

theorem CompactExtensionData.in_chart (E : CompactExtensionData U S m)
    (T : SmoothVolumeChart d) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (hS : MeasurableSet S) (hbS : Bornology.IsBounded S)
    (hSU : S ⊆ U) (hUD : U ⊆ T.homeomorph ⁻¹' D) :
    Nonempty (CompactExtensionData D (T.homeomorph.symm ⁻¹' S) m) := by
  obtain ⟨R, hR⟩ := hbS.closure.subset_ball (0 : Space d)
  let V : Set (Space d) := ball 0 R
  let W : Set (Space d) := T.homeomorph.symm ⁻¹' V
  have hV : IsOpen V := isOpen_ball
  have hbV : Bornology.IsBounded V := isBounded_ball
  have hW : IsOpen W := hV.preimage T.homeomorph.symm.continuous
  have hbW : Bornology.IsBounded W := VolumePullback.preimage_bounded T.homeomorph.symm hbV
  have hK : IsCompact (T.homeomorph.symm ⁻¹' closure S) :=
    (T.homeomorph.symm.isCompact_preimage).mpr
      (isCompact_of_isClosed_isBounded isClosed_closure hbS.closure)
  obtain ⟨η, hη, hηc, hηW, _, δ, hδ, hηone⟩ :=
    Mollification.exists_compact_cutoff hK hW hbW (preimage_mono hR)
  let φ : SmoothCutoff.Coefficient d := ⟨η, hη, hηc, subset_univ _⟩
  let P : graph D m →L[ℝ] graph U m := (restrictL hUD hU).comp (T.pullback hD hbD)
  let Q : graph (univ : Set (Space d)) m →L[ℝ] graph W m :=
    (T.symm.pullback hV hbV).comp (restrictL (subset_univ V) hV.measurableSet)
  let L := (compactExtension hW hbW φ hηW).comp (Q.comp (E.operator.comp P))
  refine ⟨⟨L, tsupport φ, φ.compact, ?_, ?_⟩⟩
  · intro u
    have hp : scalarMap U m (P u) =ᵐ[volume.restrict S]
        fun x => scalarMap D m u (T.homeomorph x) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU
          (restrict_component_ae hUD (T.pullback hD hbD u) (root d m)),
        ae_restrict_of_ae_restrict_of_subset (hSU.trans hUD) (T.pullback_ae hD hbD u)] with x h₁ h₂
      exact h₁.trans h₂
    have he : scalarMap univ m (E.operator (P u)) =ᵐ[volume.restrict S]
        fun x => scalarMap D m u (T.homeomorph x) := by
      filter_upwards [E.agreement (P u), hp] with x h₁ h₂
      exact h₁.trans h₂
    have hsV : S ⊆ V := subset_closure.trans hR
    have hsW : T.homeomorph.symm ⁻¹' S ⊆ W := preimage_mono hsV
    have hq : scalarMap W m (Q (E.operator (P u))) =ᵐ[volume.restrict W]
        fun x => scalarMap univ m (E.operator (P u)) (T.homeomorph.symm x) := by
      filter_upwards [T.symm.pullback_ae hV hbV (restrict (subset_univ V) (E.operator (P u))),
        T.symm.congr_ae (restrict_component_ae (subset_univ V) (E.operator (P u)) (root d m))]
        with x h₁ h₂
      exact h₁.trans h₂
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsW
        (compactExtension_scalar_inside hW hbW φ hηW (Q (E.operator (P u)))),
      ae_restrict_of_ae_restrict_of_subset hsW hq, T.symm.congr_ae he,
      ae_restrict_mem (hS.preimage T.homeomorph.symm.continuous.measurable)] with x h₁ h₂ h₃ hx
    change scalarMap univ m (compactExtension hW hbW φ hηW (Q (E.operator (P u)))) x = _
    have hone : φ x = 1 := hηone x
      (self_subset_cthickening _ (show x ∈ T.homeomorph.symm ⁻¹' closure S from subset_closure hx))
    rw [h₁, hone, one_mul, h₂]
    simpa only [SmoothVolumeChart.symm, Homeomorph.apply_symm_apply] using h₃
  · intro u
    exact compactExtension_scalar_support hW hbW φ hηW (Q (E.operator (P u)))

end HotSpots.WeakArray
