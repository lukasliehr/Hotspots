import HotSpots.Foundations.DensityPerturbation

/-! Energy error caused by a bounded density change on a small exceptional set. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.DensityPerturbation

theorem energy_defect_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h G U : α → ℝ} {E : Set α} (hE : MeasurableSet E)
    {L ev base : ℝ} (hL : 0 ≤ L) (hev : 0 ≤ ev) (hgap : base ≤ ev)
    (hG : Integrable G μ) (hU : Integrable U μ)
    (hhG : Integrable (fun x => h x * G x) μ)
    (hhU : Integrable (fun x => h x * U x) μ)
    (hh : ∀ᵐ x ∂μ, h x ∈ Icc 0 1)
    (hGb : ∀ᵐ x ∂μ, G x ∈ Icc 0 L)
    (hUb : ∀ᵐ x ∂μ, U x ∈ Icc 0 1)
    (houtside : ∀ᵐ x ∂μ, x ∉ E → h x = 1)
    (heigen : (∫ x, h x * G x ∂μ) = ev * ∫ x, h x * U x ∂μ) :
    (∫ x, G x ∂μ) - base * (∫ x, U x ∂μ) ≤ L * μ.real E + (ev - base) := by
  have hsmall : (∫ x, G x ∂μ) - (∫ x, h x * G x ∂μ) ≤ L * μ.real E := by
    rw [← integral_sub hG hhG]
    have hbound : ∀ᵐ x ∂μ, G x - h x * G x ≤ E.indicator (fun _ => L) x := by
      filter_upwards [hh, hGb, houtside] with x hx hgx hout
      by_cases hex : x ∈ E
      · rw [indicator_of_mem hex]
        exact (sub_le_self _ (mul_nonneg hx.1 hgx.1)).trans hgx.2
      · rw [indicator_of_notMem hex, hout hex, one_mul, sub_self]
    calc
      _ ≤ ∫ x, E.indicator (fun _ => L) x ∂μ :=
        integral_mono_ae (hG.sub hhG) ((integrable_const L).indicator hE) hbound
      _ = L * μ.real E := by rw [integral_indicator hE]; simp [mul_comm]
  have hmass : (∫ x, U x ∂μ) ≤ 1 := by
    simpa using integral_mono_ae hU (integrable_const (1 : ℝ)) (hUb.mono fun _ hx => hx.2)
  have hweighted : (∫ x, h x * U x ∂μ) ≤ ∫ x, U x ∂μ := by
    apply integral_mono_ae hhU hU
    filter_upwards [hh, hUb] with x hx hux
    exact (mul_le_mul_of_nonneg_right hx.2 hux.1).trans_eq (one_mul _)
  have hevw := mul_le_mul_of_nonneg_left hweighted hev
  have hδ := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hgap)
  rw [← heigen] at hevw
  nlinarith

end HotSpots.DensityPerturbation
