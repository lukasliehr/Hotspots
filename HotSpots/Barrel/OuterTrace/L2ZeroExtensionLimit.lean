import HotSpots.Sobolev.Compactness.WeightRestriction
import HotSpots.Sobolev.Calculus.SobolevLimit

/-! Raw L2 error limits pass to the base measure and to zero extensions.
The final assertion uses the closed original weak graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.BoundedWeight
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} (W : BoundedWeight μ)

theorem integral_norm_sq_tendsto_zero_toBase {f : ℕ → α → E}
    (hf : ∀ n, MemLp (f n) 2 W.measure)
    (ht : Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂W.measure) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hl : 0 < (W.lower : ℝ) := by exact_mod_cast W.lower_pos
  have hb (n : ℕ) : (∫ x, ‖f n x‖ ^ 2 ∂μ) ≤
      (W.lower : ℝ)⁻¹ * ∫ x, ‖f n x‖ ^ 2 ∂W.measure := by
    have h := W.integral_norm_sq_lower (W.memLp_iff.mp (hf n))
    have h' : (∫ x, ‖f n x‖ ^ 2 ∂μ) * (W.lower : ℝ) ≤
        ∫ x, ‖f n x‖ ^ 2 ∂W.measure := by simpa only [mul_comm] using h
    simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hl).mpr h'
  apply squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) hb
  simpa only [mul_zero] using ht.const_mul (W.lower : ℝ)⁻¹

end HotSpots.BoundedWeight

namespace HotSpots.Sobolev
variable {d : ℕ} {D K : Set (Space d)}

theorem zero_extension_memLp {E : Type*} [NormedAddCommGroup E]
    (hK : MeasurableSet K) {f : Space d → E}
    (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (K.indicator f) 2 (volume.restrict D) :=
  ((memLp_indicator_iff_restrict hK).mpr hf).mono_measure Measure.restrict_le_self

theorem zero_extension_error_integral {E : Type*} [NormedAddCommGroup E]
    (hK : MeasurableSet K) (hKD : K ⊆ D) (f g : Space d → E) :
    (∫ x in D, ‖K.indicator f x - K.indicator g x‖ ^ 2) =
      ∫ x in K, ‖f x - g x‖ ^ 2 := by
  classical
  have he : (fun x => ‖K.indicator f x - K.indicator g x‖ ^ 2) =
      K.indicator (fun x => ‖f x - g x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [he, integral_indicator hK, Measure.restrict_restrict_of_subset hKD]

theorem zero_extension_of_graph_limit (hK : MeasurableSet K) (hKD : K ⊆ D)
    {f : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    (hext : ∀ n, HasH1Gradient D (K.indicator (f n)) (K.indicator (G n)))
    {u : Space d → ℝ} {H : Space d → Space d}
    (hu : HasH1Gradient K u H)
    (hf : Tendsto (fun n => ∫ x in K, ‖f n x - u x‖ ^ 2) atTop (𝓝 0))
    (hG : Tendsto (fun n => ∫ x in K, ‖G n x - H x‖ ^ 2) atTop (𝓝 0)) :
    HasH1Gradient D (K.indicator u) (K.indicator H) := by
  apply hasH1Gradient_of_integral_tendsto (l := atTop) hext
    (zero_extension_memLp hK hu.1) (zero_extension_memLp hK hu.2.1)
  · simpa only [zero_extension_error_integral hK hKD] using hf
  · simpa only [zero_extension_error_integral hK hKD] using hG

end HotSpots.Sobolev
