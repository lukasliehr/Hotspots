import HotSpots.Barrel.Angular.BarrelPolarMeasure
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! A measurable bounded positive base density gives the actual weighted
weak-gradient graph on every barrel above that base. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.Barrel

structure BaseWeight {k : ℕ} (D : Set (Space k)) where
  density : Space k → ℝ≥0
  measurable : Measurable density
  lower : ℝ≥0
  upper : ℝ≥0
  lower_pos : 0 < lower
  lower_bound : ∀ x ∈ D, lower ≤ density x
  upper_bound : ∀ x ∈ D, density x ≤ upper

namespace BaseWeight

variable {k : ℕ} {D : Set (Space k)} (W : BaseWeight D)

def ennDensity : Space k → ℝ≥0∞ := fun x => W.density x

theorem measurable_ennDensity : Measurable W.ennDensity := W.measurable.coe_nnreal_ennreal

def onBarrel (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) :
    WeightedSobolev.Weight (domain p D R) where
  density z := W.density (coordinates k p z).1
  measurable := (W.measurable.comp (measurable_fst.comp (coordinates k p).continuous.measurable)).aemeasurable
  lower := W.lower
  upper := W.upper
  lower_pos := W.lower_pos
  lower_bound := by
    filter_upwards [ae_restrict_mem (domain_open p ho hR).measurableSet] with z hz
    exact W.lower_bound _ hz.1
  upper_bound := by
    filter_upwards [ae_restrict_mem (domain_open p ho hR).measurableSet] with z hz
    exact W.upper_bound _ hz.1

theorem onBarrel_measure (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ}
    (hR : ContinuousOn R (closure D)) :
    (W.onBarrel p ho hR).measure = weightedVolume p D R W.ennDensity := rfl

end BaseWeight
end HotSpots.Barrel
