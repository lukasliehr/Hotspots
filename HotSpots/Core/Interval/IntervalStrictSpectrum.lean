import HotSpots.Core.Interval.FormStrictSpectrum
import HotSpots.Core.Interval.IntervalWeightMinmax

/-! The constructed weighted interval spectra have no repeated values. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.Interval

theorem mixedValue_strictMono {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    StrictMono (mixedValue hA (continuousWeight hA w hw.continuousOn hp)) := by
  unfold mixedValue
  apply Variational.formValue_strictMono_of_simple
  intro μ u v hu hv
  exact mixed_form_simple hA w hw hp u v hu hv

theorem neumannValue_strictMono {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    StrictMono (neumannValue hA (continuousWeight hA w hw.continuousOn hp)) := by
  unfold neumannValue
  apply Variational.formValue_strictMono_of_simple
  intro μ u v hu hv
  exact neumann_form_simple hA w hw hp u v hu hv

end HotSpots.Interval
