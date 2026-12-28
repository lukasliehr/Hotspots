import HotSpots.Regularity.BoundaryH2.L2RawEstimates

/-! Raw L2 norms under restriction and actual zero extension. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Raw
variable {d : ℕ} {D S : Set (Space d)} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Space d → E}

theorem restrict_size_le (hSD : S ⊆ D) (hf : MemLp f 2 (volume.restrict D)) :
    size (volume.restrict S) f ≤ size (volume.restrict D) f := by
  apply (sq_le_sq₀ (size_nonneg _) (size_nonneg _)).mp
  rw [size_sq (hf.mono_measure (Measure.restrict_mono_set volume hSD)), size_sq hf]
  exact integral_mono_measure (Measure.restrict_mono_set volume hSD)
    (Eventually.of_forall fun x => sq_nonneg ‖f x‖) hf.norm.integrable_sq

theorem indicator_size (hS : MeasurableSet S) (hSD : S ⊆ D)
    (hf : MemLp f 2 (volume.restrict S)) :
    size (volume.restrict D) (S.indicator f) = size (volume.restrict S) f := by
  have hi : MemLp (S.indicator f) 2 (volume.restrict D) :=
    ((memLp_indicator_iff_restrict hS).mpr hf).mono_measure Measure.restrict_le_self
  apply (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
  rw [size_sq hi, size_sq hf]
  calc
    _ = ∫ x in D, S.indicator (fun y => ‖f y‖ ^ 2) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx]
    _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict_of_subset hSD]

theorem supported_size (hS : MeasurableSet S) (hSD : S ⊆ D)
    (hf : MemLp f 2 (volume.restrict D))
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ S → f x = 0) :
    size (volume.restrict D) f = size (volume.restrict S) f := by
  calc
    _ = size (volume.restrict D) (S.indicator f) := by
      apply size_congr
      filter_upwards [hz] with x hx
      by_cases hm : x ∈ S
      · simp only [indicator_of_mem hm]
      · simp only [indicator_of_notMem hm, hx hm]
    _ = _ := indicator_size hS hSD (hf.mono_measure (Measure.restrict_mono_set volume hSD))

end HotSpots.L2Raw
