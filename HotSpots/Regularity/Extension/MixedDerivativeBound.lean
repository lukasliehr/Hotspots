import HotSpots.Regularity.Extension.RepeatedCoordinateFTC
import HotSpots.Regularity.Extension.SmoothDerivativeSupport
import HotSpots.Sobolev.Interval.IntervalBounds

/-! The repeated-coordinate fundamental theorem and scalar Cauchy-Schwarz
give the high-order pointwise estimate on one fixed compact support. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace HotSpots.CoordinateFTC
variable {d : ℕ} {K : Set (Space d)}

def mixed (φ : SmoothWeakArray.Test d) : SmoothWeakArray.Test d :=
  φ.iterateDirections (List.ofFn (id : Fin d → Fin d))

theorem full_mixed_norm_bound (φ : SmoothWeakArray.Test d) (x : Space d) :
    ‖φ x‖ ≤ ∫ y, ‖mixed φ y‖ := by
  have hi : Integrable (mixed φ : Space d → ℝ) :=
    (mixed φ).smooth.continuous.integrable_of_hasCompactSupport (mixed φ).compact
  have h := ENNReal.toReal_mono (hasFiniteIntegral_iff_enorm.mpr hi.2).ne (full_mixed_bound φ x)
  simpa only [toReal_enorm, ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable] using h

theorem supported_integral_norm_le (hK : IsCompact K) (φ : SmoothWeakArray.Test d) (hs : tsupport φ ⊆ K) :
    (∫ y, ‖φ y‖) ≤ Real.sqrt ((volume.restrict K).real univ) * ‖SmoothWeakArray.scalar univ φ‖ := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.isBounded.measure_lt_top (μ := volume)⟩
  have hf := test_memLp (K := K) φ.smooth φ.compact
  have hu := test_memLp (K := (univ : Set (Space d))) φ.smooth φ.compact
  have he : (∫ y in K, ‖φ y‖) = ∫ y, ‖φ y‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), norm_zero]
  have hnorm : ‖hf.norm.toLp (fun y => ‖φ y‖)‖ ≤ ‖SmoothWeakArray.scalar univ φ‖ := by
    rw [RealLine.l2_norm_norm hf]
    have hμ : volume.restrict K ≤ volume.restrict (univ : Set (Space d)) := by
      rw [Measure.restrict_univ]
      exact Measure.restrict_le_self
    exact RealLine.l2_norm_mono_measure hμ hu
  calc
    _ = ∫ y in K, ‖φ y‖ := he.symm
    _ = ‖∫ y in K, ‖φ y‖‖ := (Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)).symm
    _ ≤ Real.sqrt ((volume.restrict K).real univ) * ‖hf.norm.toLp (fun y => ‖φ y‖)‖ :=
      RealLine.norm_integral_le_l2 _ hf.norm
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)

theorem compact_mixed_l2_bound (hK : IsCompact K) (φ : SmoothWeakArray.Test d) (hs : tsupport φ ⊆ K)
    (x : Space d) : ‖φ x‖ ≤ Real.sqrt ((volume.restrict K).real univ) * ‖SmoothWeakArray.scalar univ (mixed φ)‖ :=
  (full_mixed_norm_bound φ x).trans
    (supported_integral_norm_le hK (mixed φ) ((φ.iterateDirections_tsupport _).trans hs))

end HotSpots.CoordinateFTC
