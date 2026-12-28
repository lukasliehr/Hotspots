import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge
import HotSpots.Sobolev.Cylinder.WeightedDomainRestriction

/-! Measurable zero extension of a scalar L2 function. No weak-graph extension is asserted. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D U : Set (Space d)} (W : Weight D) (V : Weight U)

def scalarZeroExtension (u : ScalarL2 V) : Space d → ℝ := U.indicator u

theorem scalarZeroExtension_memLp (hU : MeasurableSet U) (u : ScalarL2 V) :
    MemLp (scalarZeroExtension V u) 2 W.measure := by
  apply W.memLp_iff.mpr
  have hv : MemLp (u : Space d → ℝ) 2 (volume.restrict U) := V.memLp_iff.mp (Lp.memLp u)
  have he : MemLp (U.indicator (u : Space d → ℝ)) 2 volume := (memLp_indicator_iff_restrict hU).mpr hv
  exact he.mono_measure (Measure.restrict_le_self (s := D))

theorem scalarZeroError_memLp (hU : MeasurableSet U) (f : ScalarL2 W) (u : ScalarL2 V) :
    MemLp (fun z => f z - scalarZeroExtension V u z) 2 W.measure :=
  (Lp.memLp f).sub (scalarZeroExtension_memLp W V hU u)

theorem real_norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, Real.norm_eq_abs, sq_abs]

theorem scalarZeroError_core_square (hU : MeasurableSet U) (hUD : U ⊆ D)
    (F : graph W) (u : ScalarL2 V) :
    (∫ z, (scalarMap W F z - scalarZeroExtension V u z) ^ 2 ∂V.measure) =
      ‖scalarMap V (restrictTo W V hUD F) - u‖ ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  have hmem : ∀ᵐ z ∂V.measure, z ∈ U := V.ae_iff.mpr (ae_restrict_mem hU)
  filter_upwards [restrictTo_scalar W V hUD F, Lp.coeFn_sub (scalarMap V (restrictTo W V hUD F)) u, hmem] with z hr hs hz
  simp only [scalarZeroExtension, indicator_of_mem hz, hs, Pi.sub_apply, hr, Real.norm_eq_abs, sq_abs]

end HotSpots.WeightedSobolev
