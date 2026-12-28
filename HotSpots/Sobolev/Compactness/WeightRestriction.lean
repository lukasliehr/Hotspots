import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Restriction of the actual bounded density and integral comparison for weak gradients. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (W : BoundedWeight μ)

theorem integral_norm_sq_upper {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂W.measure) ≤ (W.upper : ℝ) * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := hf.norm.integrable_sq.smul_measure (c := (W.upper : ℝ≥0∞)) ENNReal.coe_ne_top
  have h := integral_mono_measure W.measure_le_upper
    (Eventually.of_forall (fun x => sq_nonneg ‖f x‖)) hi
  simpa only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] using h

theorem integral_norm_sq_lower {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f 2 μ) :
    (W.lower : ℝ) * (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x‖ ^ 2 ∂W.measure := by
  have hi := (W.memLp_iff.mpr hf).norm.integrable_sq
  have h := integral_mono_measure W.lower_smul_le
    (Eventually.of_forall (fun x => sq_nonneg ‖f x‖)) hi
  simpa only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] using h

variable {d : ℕ} {K U : Set (Space d)}

/-- Project before substituting an indexed weight, avoiding comparison of its two base measures. -/
theorem upper_mk (density : α → ℝ≥0) (hd : AEMeasurable density μ) (lower upper : ℝ≥0)
    (hl : 0 < lower) (hlb : ∀ᵐ x ∂μ, lower ≤ density x) (hub : ∀ᵐ x ∂μ, density x ≤ upper) :
    (⟨density, hd, lower, upper, hl, hlb, hub⟩ : BoundedWeight μ).upper = upper := rfl

theorem lower_mk (density : α → ℝ≥0) (hd : AEMeasurable density μ) (lower upper : ℝ≥0)
    (hl : 0 < lower) (hlb : ∀ᵐ x ∂μ, lower ≤ density x) (hub : ∀ᵐ x ∂μ, density x ≤ upper) :
    (⟨density, hd, lower, upper, hl, hlb, hub⟩ : BoundedWeight μ).lower = lower := rfl

def restrictDomain (W : BoundedWeight (volume.restrict K)) (hUK : U ⊆ K) :
    BoundedWeight (volume.restrict U) where
  density := W.density
  measurable := by
    have h := W.measurable.restrict (s := U)
    rwa [Measure.restrict_restrict_of_subset hUK] at h
  lower := W.lower
  upper := W.upper
  lower_pos := W.lower_pos
  lower_bound := by
    have h : ∀ᵐ x ∂(volume.restrict K).restrict U, W.lower ≤ W.density x :=
      ae_restrict_of_ae W.lower_bound
    rwa [Measure.restrict_restrict_of_subset hUK] at h
  upper_bound := by
    have h : ∀ᵐ x ∂(volume.restrict K).restrict U, W.density x ≤ W.upper :=
      ae_restrict_of_ae W.upper_bound
    rwa [Measure.restrict_restrict_of_subset hUK] at h

theorem measure_restrictDomain (W : BoundedWeight (volume.restrict K)) (hUK : U ⊆ K)
    (hU : MeasurableSet U) : (W.restrictDomain hUK).measure = W.measure.restrict U := by
  unfold measure
  rw [restrict_withDensity hU, Measure.restrict_restrict_of_subset hUK]
  rfl

theorem restrictDomain_upper (W : BoundedWeight (volume.restrict K)) (hUK : U ⊆ K) :
    (W.restrictDomain hUK).upper = W.upper := by
  unfold restrictDomain
  exact upper_mk _ _ _ _ _ _ _

theorem restrictDomain_lower (W : BoundedWeight (volume.restrict K)) (hUK : U ⊆ K) :
    (W.restrictDomain hUK).lower = W.lower := by
  unfold restrictDomain
  exact lower_mk _ _ _ _ _ _ _

end HotSpots.BoundedWeight
