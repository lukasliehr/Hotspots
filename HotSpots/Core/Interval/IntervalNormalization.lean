import HotSpots.Core.Interval.IntervalPositiveSolution

/-! Normalization of a positive mixed classical eigenfunction at the right
endpoint, retaining the full weak equation and strict derivative sign. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine.ClassicalFlux

def scaled {A μ : ℝ} {w f g : ℝ → ℝ} (c : ClassicalFlux A μ w f g) (r : ℝ) :
    ClassicalFlux A μ w (fun t => r * f t) (fun t => r * g t) where
  value := fun t => r * c.value t
  flux := fun t => r * c.flux t
  value_contDiff := contDiffOn_const.mul c.value_contDiff
  flux_contDiff := contDiffOn_const.mul c.flux_contDiff
  value_ae := c.value_ae.mono fun _ ht => congrArg (fun z : ℝ => r * z) ht
  flux_ae := by
    filter_upwards [c.flux_ae] with t ht
    rw [ht]
    ring
  value_derivative := by
    intro t ht
    convert (c.value_derivative t ht).const_mul r using 1 <;> first | rfl | ring
  flux_derivative := by
    intro t ht
    convert (c.flux_derivative t ht).const_mul r using 1 <;> first | rfl | ring

end HotSpots.RealLine.ClassicalFlux

namespace HotSpots.Interval

open RealLine

structure NormalizedMixedSolution (A μ : ℝ) (w : ℝ → ℝ) where
  value : ℝ → ℝ
  smooth : ContDiffOn ℝ 2 value (Icc 0 A)
  equation : ∀ t ∈ Icc 0 A, HasDerivWithinAt (fun s => w s * derivWithin value (Icc 0 A) s)
    (-μ * (w t * value t)) (Icc 0 A) t
  left_zero : value 0 = 0
  right_neumann : derivWithin value (Icc 0 A) A = 0
  normalized : value A = 1
  positive : ∀ t ∈ Ioc 0 A, 0 < value t
  derivative_positive : ∀ t ∈ Ico 0 A, 0 < derivWithin value (Icc 0 A) t
  weak_pair : HasWeakDerivative (Ioo 0 A) value (derivWithin value (Icc 0 A))
  weak_equation : MixedEquation A μ w value (derivWithin value (Icc 0 A))

def normalizedOfPositive {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (c : ClassicalFlux A μ w f g) (hμ : 0 < μ)
    (h0 : c.value 0 = 0) (hEnd : c.flux A = 0)
    (hpos : ∀ t ∈ Ioc 0 A, 0 < c.value t) : NormalizedMixedSolution A μ w := by
  let d := c.scaled (c.value A)⁻¹
  have hApos : 0 < c.value A := hpos A ⟨hA, le_rfl⟩
  have hd0 : d.value 0 = 0 := by change (c.value A)⁻¹ * c.value 0 = 0; rw [h0, mul_zero]
  have hdEnd : d.flux A = 0 := by change (c.value A)⁻¹ * c.flux A = 0; rw [hEnd, mul_zero]
  have hdpos : ∀ t ∈ Ioc 0 A, 0 < d.value t :=
    fun t ht => mul_pos (inv_pos.mpr hApos) (hpos t ht)
  have hdN : derivWithin d.value (Icc 0 A) A = 0 := by
    rw [d.derivWithin_value hA ⟨hA.le, le_rfl⟩, hdEnd, zero_div]
  have hweak := classical_mixed_implies_weak hA w d.value hw hp d.value_contDiff
    (fun _ ht => d.classical_equation hA hp ht) hd0 hdN
  exact {
    value := d.value
    smooth := d.value_contDiff
    equation := fun _ ht => d.classical_equation hA hp ht
    left_zero := hd0
    right_neumann := hdN
    normalized := inv_mul_cancel₀ hApos.ne'
    positive := hdpos
    derivative_positive := d.derivative_pos_of_value_pos hA hw.continuousOn hp hμ hdpos hdEnd
    weak_pair := hweak.1
    weak_equation := hweak.2.2 }

end HotSpots.Interval
