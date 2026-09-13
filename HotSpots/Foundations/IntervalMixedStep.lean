import HotSpots.Foundations.IntervalMixedTruncation
import HotSpots.Foundations.IntervalHeatDecay
import HotSpots.Foundations.SubspaceStep
import HotSpots.Foundations.ShiftedTruncationTests

/-! Actual mixed cylinder resolvents for every positive step. The constructed
negative and shifted positive parts are admissible variational tests. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Interval

open WeightedSobolev

variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

def mixedStepLift (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] mixedSpace hA W :=
  Variational.stepLift (V := mixedSpace hA W) (H := ScalarL2 W) (mixedInclusion hA W) (subspaceScalarMap_norm_le_one W (mixedSpace hA W)) s hs

def mixedStep (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.stepResolvent (V := mixedSpace hA W) (H := ScalarL2 W) (mixedInclusion hA W) (subspaceScalarMap_norm_le_one W (mixedSpace hA W)) s hs

theorem mixedStep_variational (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (v : mixedSpace hA W) :
    inner ℝ (scalarMap W (mixedStepLift hA W s hs f).val) (scalarMap W v.val) +
      s * energy W (mixedStepLift hA W s hs f).val v.val = inner ℝ f (scalarMap W v.val) :=
  subspace_step_variational W (mixedSpace hA W) (subspaceScalarMap_norm_le_one W (mixedSpace hA W)) s hs f v

theorem mixedStep_unique (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (u : mixedSpace hA W)
    (hu : ∀ v : mixedSpace hA W, inner ℝ (scalarMap W u.val) (scalarMap W v.val) +
      s * energy W u.val v.val = inner ℝ f (scalarMap W v.val)) : u = mixedStepLift hA W s hs f :=
  subspace_step_unique W (mixedSpace hA W) (subspaceScalarMap_norm_le_one W (mixedSpace hA W)) s hs f u hu

theorem mixedStep_norm_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) :
    ‖mixedStep hA W s hs f‖ ≤ ‖f‖ :=
  Variational.stepResolvent_norm_le (V := mixedSpace hA W) (H := ScalarL2 W) _ _ _ _ _

theorem mixedStep_nonnegative (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) : ∀ᵐ x ∂W.measure, 0 ≤ mixedStep hA W s hs f x := by
  let u := mixedStepLift hA W s hs f
  exact nonneg_of_negativePart_test W (domain_open A) (domain_bounded A) (domain_convex A)
    (domain_nonempty hA) u.val f s hs hf
    (mixedStep_variational hA W s hs f (mixedNegativePart hA W u))

theorem mixedStep_order (s : ℝ) (hs : 0 < s) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, mixedStep hA W s hs f x ≤ mixedStep hA W s hs g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := mixedStep_nonnegative hA W s hs (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (mixedStep hA W s hs g)
    (mixedStep hA W s hs f)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem mixedStep_upper_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, f x ≤ c) : ∀ᵐ x ∂W.measure, mixedStep hA W s hs f x ≤ c := by
  let : IsFiniteMeasure (volume.restrict (domain A)) :=
    ⟨by simpa using (domain_bounded A).measure_lt_top (μ := volume)⟩
  let u := mixedStepLift hA W s hs f
  exact le_of_shiftedPositivePart_test W (domain_open A) (domain_bounded A) (domain_convex A)
    (domain_nonempty hA) u.val f s hs c hf
    (mixedStep_variational hA W s hs f (mixedShiftedPositivePart hA W c hc0 u))

end HotSpots.Interval
