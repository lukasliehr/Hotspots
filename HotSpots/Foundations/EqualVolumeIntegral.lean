import HotSpots.Foundations.VolumeInertiaBound

/-! An elementary equal-volume comparison: moving mass from below a fixed
threshold to above it increases the integral. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace HotSpots

theorem equal_volume_integral_le {d : ℕ} {D A : Set (Space d)}
    (hD : MeasurableSet D) (hA : MeasurableSet A)
    (hDf : volume D ≠ ⊤) (hAf : volume A ≠ ⊤) (hv : volume D = volume A)
    {f : Space d → ℝ} (hfD : IntegrableOn f D volume) (hfA : IntegrableOn f A volume)
    (c : ℝ) (hDlow : ∀ x ∈ D \ A, f x ≤ c) (hAhigh : ∀ x ∈ A \ D, c ≤ f x) :
    (∫ x in D, f x) ≤ ∫ x in A, f x := by
  have hdiff : volume.real (D \ A) = volume.real (A \ D) := by
    have hDA := measureReal_inter_add_sdiff (μ := volume) (s := D) hA hDf
    have hAD := measureReal_inter_add_sdiff (μ := volume) (s := A) hD hAf
    have hvreal : volume.real D = volume.real A := congrArg ENNReal.toReal hv
    rw [inter_comm A D] at hAD
    linarith
  have hlower : c * volume.real (A \ D) ≤ ∫ x in A \ D, f x := by
    calc
      _ = ∫ _x in A \ D, c := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ _ := setIntegral_mono_on
        (integrableOn_const (measure_ne_top_of_subset sdiff_subset hAf))
        (hfA.mono_set sdiff_subset) (hA.diff hD) hAhigh
  have hupper : (∫ x in D \ A, f x) ≤ c * volume.real (D \ A) := by
    calc
      _ ≤ ∫ _x in D \ A, c := setIntegral_mono_on (hfD.mono_set sdiff_subset)
        (integrableOn_const (measure_ne_top_of_subset sdiff_subset hDf)) (hD.diff hA) hDlow
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring
  have hDs := integral_inter_add_sdiff (μ := volume) (f := f) hA hfD
  have hAs := integral_inter_add_sdiff (μ := volume) (f := f) hD hfA
  rw [inter_comm A D] at hAs
  rw [hdiff] at hupper
  linarith

end HotSpots
