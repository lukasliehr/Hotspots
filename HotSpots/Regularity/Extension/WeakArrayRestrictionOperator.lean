import HotSpots.Regularity.Extension.WeakArrayRestriction

/-! The previously constructed componentwise restriction as a bounded linear
map on the complete finite weak-array spaces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D U : Set (Space d)}

def restrictAmbientL (hUD : U ⊆ D) (hU : MeasurableSet U) : Ambient D m →L[ℝ] Ambient U m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word d m => WeakPartial.Scalar U)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun w =>
      (L2Restriction.restrictL hU (Measure.restrict_restrict_of_subset hUD).symm).comp (component D m w)))

theorem restrictAmbientL_apply (hUD : U ⊆ D) (hU : MeasurableSet U) (u : Ambient D m) :
    restrictAmbientL hUD hU u = restrictAmbient hUD u := rfl

def restrictL (hUD : U ⊆ D) (hU : MeasurableSet U) : graph D m →L[ℝ] graph U m :=
  ((restrictAmbientL hUD hU).comp (graph D m).subtypeL).codRestrict _ (restrictAmbient_mem hUD)

theorem restrictL_apply (hUD : U ⊆ D) (hU : MeasurableSet U) (u : graph D m) :
    restrictL hUD hU u = restrict hUD u := rfl

end HotSpots.WeakArray
