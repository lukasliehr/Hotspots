import HotSpots.Core.SpectralGap.ConditionalAverage

/-! Identifying the scalar moment formulas with the actual conditional
integrals, including the centered second moment. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open IntervalPerturbation

theorem average_eq_div_integral (A ε a : ℝ) (f : ℝ → ℝ) :
    average A ε a f = (∫ x in Ioo 0 A, density a ε x * f x) / partition A ε a := by
  unfold average rho
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  ring

theorem average_power (A ε a : ℝ) (k : ℕ) :
    average A ε a (fun x => x ^ k) = moment A ε k a / partition A ε a := by
  rw [average_eq_div_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem average_id (A ε a : ℝ) : average A ε a (fun x => x) = mean A ε a := by
  have h := average_power A ε a 1
  simp only [pow_one] at h
  exact h

theorem variance_eq_average_centered {A : ℝ} (hA : 0 < A) (ε a : ℝ) :
    variance A ε a = average A ε a (fun x => (x - mean A ε a) ^ 2) := by
  rw [variance_eq_centered hA, average_eq_div_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end HotSpots.ConditionalKernel
