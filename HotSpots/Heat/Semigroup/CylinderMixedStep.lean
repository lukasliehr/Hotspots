import HotSpots.Spectrum.Forms.CylinderMixedSpectrum
import HotSpots.Heat.Semigroup.SubspaceStep
import HotSpots.Heat.Semigroup.ShiftedTruncationTests

/-! Actual mixed cylinder resolvents for every positive step. The constructed
negative and shifted positive parts are admissible variational tests. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

def mixedStepLift (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] mixedSpace hA ho hb hc hn W :=
  Variational.stepLift (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W) (mixed_inclusion_norm_le_one hA ho hb hc hn W) s hs

def mixedStep (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.stepResolvent (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) (mixedInclusion hA ho hb hc hn W) (mixed_inclusion_norm_le_one hA ho hb hc hn W) s hs

theorem mixedStep_variational (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (v : mixedSpace hA ho hb hc hn W) :
    inner ℝ (scalarMap W (mixedStepLift hA ho hb hc hn W s hs f).val) (scalarMap W v.val) +
      s * energy W (mixedStepLift hA ho hb hc hn W s hs f).val v.val = inner ℝ f (scalarMap W v.val) :=
  subspace_step_variational W (mixedSpace hA ho hb hc hn W) (mixed_inclusion_norm_le_one hA ho hb hc hn W) s hs f v

theorem mixedStep_unique (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W, inner ℝ (scalarMap W u.val) (scalarMap W v.val) +
      s * energy W u.val v.val = inner ℝ f (scalarMap W v.val)) : u = mixedStepLift hA ho hb hc hn W s hs f :=
  subspace_step_unique W (mixedSpace hA ho hb hc hn W) (mixed_inclusion_norm_le_one hA ho hb hc hn W) s hs f u hu

theorem mixedStep_norm_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) :
    ‖mixedStep hA ho hb hc hn W s hs f‖ ≤ ‖f‖ :=
  Variational.stepResolvent_norm_le (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W) _ _ _ _ _

theorem mixedStep_basis (s : ℝ) (hs : 0 < s) (j : ℕ) :
    mixedStep hA ho hb hc hn W s hs ((mixedSpectrum hA ho hb hc hn W).basis j) =
      (1 + s * mixedValue hA ho hb hc hn W j)⁻¹ • (mixedSpectrum hA ho hb hc hn W).basis j := by
  rw [← mixedVector_scalar hA ho hb hc hn W j]
  apply Variational.stepResolvent_eigenvector (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
  exact mixedVector_eigen hA ho hb hc hn W j

theorem mixedStep_nonnegative (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) : ∀ᵐ x ∂W.measure, 0 ≤ mixedStep hA ho hb hc hn W s hs f x := by
  let u := mixedStepLift hA ho hb hc hn W s hs f
  exact nonneg_of_negativePart_test W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) u.val f s hs hf
    (mixedStep_variational hA ho hb hc hn W s hs f (mixedNegativePart hA ho hb hc hn W u))

theorem mixedStep_order (s : ℝ) (hs : 0 < s) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, mixedStep hA ho hb hc hn W s hs f x ≤ mixedStep hA ho hb hc hn W s hs g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := mixedStep_nonnegative hA ho hb hc hn W s hs (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (mixedStep hA ho hb hc hn W s hs g)
    (mixedStep hA ho hb hc hn W s hs f)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem mixedStep_upper_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, f x ≤ c) : ∀ᵐ x ∂W.measure, mixedStep hA ho hb hc hn W s hs f x ≤ c := by
  let : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  let u := mixedStepLift hA ho hb hc hn W s hs f
  exact le_of_shiftedPositivePart_test W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) u.val f s hs c hf
    (mixedStep_variational hA ho hb hc hn W s hs f (mixedShiftedPositivePart hA ho hb hc hn W c hc0 u))

end HotSpots.Cylinder
