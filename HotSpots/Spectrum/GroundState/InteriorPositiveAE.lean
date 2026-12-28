import HotSpots.Spectrum.GroundState.InteriorLogDichotomy
import HotSpots.Spectrum.GroundState.LocalAEDichotomy

/-! Interior strict positivity for a nonnegative nonzero local weak eigenfunction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace HotSpots.LogEnergy

variable {d : ℕ} {K : Set (Space d)}
  (W : WeightedSobolev.Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty) {f : Space d → ℝ} {G : Space d → Space d}
  (hf : HasH1Gradient K f G) (hp : ∀ᵐ x ∂W.measure, 0 ≤ f x) {ν : ℝ} (hν : 0 ≤ ν)
  (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d), HasH1Gradient K v H →
    HasCompactSupport v → tsupport v ⊆ K →
      (∫ x, inner ℝ (G x) (H x) ∂W.measure) = ν * ∫ x, f x * v x ∂W.measure)

include ho hb hc hn hf hp hν heigen in
theorem zero_or_positive_ae :
    (∀ᵐ x ∂W.measure, f x = 0) ∨ (∀ᵐ x ∂W.measure, 0 < f x) := by
  have hlocal : ∀ x ∈ K, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
      ((∀ᵐ y ∂volume.restrict U, f y = 0) ∨ (∀ᵐ y ∂volume.restrict U, 0 < f y)) := by
    intro x hx
    obtain ⟨R, hR, hRK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    have hr : 0 < R / 2 := by positivity
    refine ⟨ball x (R / 2), isOpen_ball, mem_ball_self hr, ?_⟩
    apply zero_or_positive_inner_ball W ho hb hc hn hf hp hν heigen hr
    simpa only [show 2 * (R / 2) = R by ring] using hRK
  have h := LocalAE.dichotomy volume hc.isPreconnected (fun x => f x = 0) (fun x => 0 < f x)
    (fun x hz hpos => by rw [hz] at hpos; exact lt_irrefl 0 hpos) hlocal
  exact h.imp W.ae_iff.mpr W.ae_iff.mpr

include ho hb hc hn hf hp hν heigen in
theorem positive_ae_of_nonzero (hne : ¬ (∀ᵐ x ∂W.measure, f x = 0)) :
    ∀ᵐ x ∂W.measure, 0 < f x :=
  (zero_or_positive_ae W ho hb hc hn hf hp hν heigen).resolve_left hne

include ho hb hc hn hf hp hν heigen in
theorem positive_ae_of_integral_sq_pos (hne : 0 < ∫ x in K, (f x) ^ 2) :
    ∀ᵐ x ∂W.measure, 0 < f x := by
  apply positive_ae_of_nonzero W ho hb hc hn hf hp hν heigen
  intro hz
  have he : (∫ x in K, (f x) ^ 2) = 0 := by
    calc
      _ = ∫ x in K, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [W.ae_iff.mp hz] with x hx
        rw [hx, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      _ = 0 := integral_zero _ _
  exact hne.ne' he

include ho hb hc hn hf hp hν heigen in
theorem positive_ae_of_weighted_integral_sq_pos (hne : 0 < ∫ x, (f x) ^ 2 ∂W.measure) :
    ∀ᵐ x ∂W.measure, 0 < f x := by
  apply positive_ae_of_nonzero W ho hb hc hn hf hp hν heigen
  intro hz
  have he : (∫ x, (f x) ^ 2 ∂W.measure) = 0 := by
    calc
      _ = ∫ x, (0 : ℝ) ∂W.measure := by
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        rw [hx, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      _ = 0 := integral_zero _ _
  exact hne.ne' he

end HotSpots.LogEnergy
