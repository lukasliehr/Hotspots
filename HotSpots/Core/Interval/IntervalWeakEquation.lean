import HotSpots.Core.Interval.IntervalGreen

/-! The unrestricted weighted Neumann equation in real interval coordinates,
with both directions of the original ambient all-H¹-test equation checked.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine

theorem weak_pair_of_original {A : ℝ} {f : Space 1 → ℝ} {G : Space 1 → Space 1}
    (hf : HasH1Gradient (domain A) f G) :
    HasWeakDerivative (Ioo 0 A) (f ∘ point) (coordinate ∘ G ∘ point) := by
  apply weakDerivative_iff_gradient.mpr
  simp only [Function.comp_def, point_coordinate]
  exact hf

theorem continuousWeight_integral_ambient {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x) (f : Space 1 → ℝ) :
    (∫ x, f x ∂(continuousWeight hA w hw hp).measure) =
      ∫ t in Ioo 0 A, w t * f (point t) := by
  have hi := continuousWeight_integral hA w hw hp (f ∘ point)
  simpa only [Function.comp_apply, point_coordinate] using hi

def NeumannEquation (A μ : ℝ) (w f g : ℝ → ℝ) : Prop :=
  ∀ v h : ℝ → ℝ, HasWeakDerivative (Ioo 0 A) v h →
    (∫ t in Ioo 0 A, w t * g t * h t) = μ * ∫ t in Ioo 0 A, w t * f t * v t

theorem neumannEquation_iff_original {A μ : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x)
    (f : Space 1 → ℝ) (G : Space 1 → Space 1) :
    NeumannEquation A μ w (f ∘ point) (coordinate ∘ G ∘ point) ↔
      ∀ v Dv, HasH1Gradient (domain A) v Dv →
        (∫ x, inner ℝ (G x) (Dv x) ∂(continuousWeight hA w hw hp).measure) =
          μ * ∫ x, f x * v x ∂(continuousWeight hA w hw hp).measure := by
  constructor
  · intro heq v Dv hv
    rw [continuousWeight_integral_ambient, continuousWeight_integral_ambient]
    have hi := heq (v ∘ point) (coordinate ∘ Dv ∘ point) (weak_pair_of_original hv)
    simpa only [Function.comp_apply, inner_eq, mul_assoc] using hi
  · intro heq v h hv
    have hi := heq (v ∘ coordinate) (point ∘ h ∘ coordinate) (weakDerivative_iff_gradient.mp hv)
    rw [continuousWeight_integral_ambient, continuousWeight_integral_ambient] at hi
    simpa only [Function.comp_apply, coordinate_point, inner_eq, mul_assoc] using hi

theorem neumannEquation_compact_tests {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (heq : NeumannEquation A μ w f g) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 A →
      (∫ t in Ioo 0 A, w t * g t * deriv φ t) = μ * ∫ t in Ioo 0 A, w t * f t * φ t := by
  intro φ hφ hc _
  exact heq φ (deriv φ) (weakDerivative_test hA.le hφ hc)

theorem weak_pair_affine {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    HasWeakDerivative (Ioo 0 A) (fun t => a + b * t) (fun _ => b) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => a + b * t) := contDiff_const.add (contDiff_const.mul contDiff_id)
  apply weakDerivative_of_ac hA hc.contDiffOn.absolutelyContinuousOnInterval
    (continuous_memLp_interval hc.continuous.continuousOn) (memLp_const b)
  exact Eventually.of_forall fun t => by
    simp

theorem neumannEquation_constant_test {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (heq : NeumannEquation A μ w f g) : μ * (∫ t in Ioo 0 A, w t * f t) = 0 := by
  have hi := heq (fun t => 1 + 0 * t) (fun _ => 0) (weak_pair_affine hA.le 1 0)
  simpa only [zero_mul, add_zero, mul_zero, mul_one, integral_zero] using hi.symm

theorem neumannEquation_linear_test {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (heq : NeumannEquation A μ w f g) :
    (∫ t in Ioo 0 A, w t * g t) = μ * ∫ t in Ioo 0 A, w t * f t * t := by
  have hi := heq (fun t => 0 + 1 * t) (fun _ => 1) (weak_pair_affine hA.le 0 1)
  simpa only [one_mul, zero_add, mul_one] using hi

theorem neumann_classical_regularity {A μ : ℝ} (hA : 0 < A) {w f g : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hf : HasWeakDerivative (Ioo 0 A) f g) (heq : NeumannEquation A μ w f g) :
    ∃ c : ClassicalFlux A μ w f g, c.flux 0 = 0 ∧ c.flux A = 0 := by
  obtain ⟨c⟩ := exists_classicalFlux hA hw hp hf (neumannEquation_compact_tests hA heq)
  exact ⟨c, c.left_flux_zero hA (neumannEquation_constant_test hA heq)
    (neumannEquation_linear_test hA heq), c.right_flux_zero hA (neumannEquation_linear_test hA heq)⟩

end HotSpots.Interval
