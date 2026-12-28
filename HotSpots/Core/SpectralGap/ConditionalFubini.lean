import HotSpots.Core.SpectralGap.ConditionalWeights

/-! Fubini for the actual joint and marginal weights. The conditional
average is its literal finite-interval integral on cylinder fibers. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fiberAverage (A ε : ℝ) (a : Space n → ℝ) (F : Space (n + 1) → E) (y : Space n) : E :=
  average A ε (a y) (fun x => F (Cylinder.point n (x, y)))

theorem fiber_weight_identity {A : ℝ} (hA : 0 < A) (ε : ℝ) (a : Space n → ℝ)
    (F : Space (n + 1) → E) (y : Space n) :
    marginalDensity A ε a y • fiberAverage A ε a F y =
      ∫ x in Ioo 0 A, jointDensity ε a (Cylinder.point n (x, y)) • F (Cylinder.point n (x, y)) := by
  unfold fiberAverage average
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_smul, marginal_times_rho hA]

variable {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)

theorem joint_fiber_integrable {F : Space (n + 1) → E}
    (hF : Integrable F (jointWeight hA hε ho a hc ha hR).measure) :
    Integrable (fun p : ℝ × Space n => jointDensity ε a (Cylinder.point n p) • F (Cylinder.point n p))
      ((volume.restrict (Ioo 0 A)).prod (volume.restrict B)) := by
  have h := ((jointWeight hA hε ho a hc ha hR).integrable_real_density_iff
    (jointWeight_density hA hε ho a hc ha hR) F).mp hF
  exact (Cylinder.point_restrict A B).integrable_comp_of_integrable h

theorem fiberAverage_integrable {F : Space (n + 1) → E}
    (hF : Integrable F (jointWeight hA hε ho a hc ha hR).measure) :
    Integrable (fiberAverage A ε a F) (marginalWeight hA hε ho a hc ha hR).measure := by
  apply ((marginalWeight hA hε ho a hc ha hR).integrable_real_density_iff
    (marginalWeight_density hA hε ho a hc ha hR) _).mpr
  exact (joint_fiber_integrable hA hε ho a hc ha hR hF).integral_prod_right.congr
    (Eventually.of_forall (fun y => (fiber_weight_identity hA ε a F y).symm))

theorem joint_integral_eq_marginal_average {F : Space (n + 1) → E}
    (hF : Integrable F (jointWeight hA hε ho a hc ha hR).measure) :
    (∫ z, F z ∂(jointWeight hA hε ho a hc ha hR).measure) =
      ∫ y, fiberAverage A ε a F y ∂(marginalWeight hA hε ho a hc ha hR).measure := by
  calc
    _ = ∫ p, jointDensity ε a (Cylinder.point n p) • F (Cylinder.point n p)
        ∂(volume.restrict (Ioo 0 A)).prod (volume.restrict B) :=
      (jointWeight_integral hA hε ho a hc ha hR F).trans (Cylinder.integral_point A B _).symm
    _ = ∫ y in B, ∫ x in Ioo 0 A,
        jointDensity ε a (Cylinder.point n (x, y)) • F (Cylinder.point n (x, y)) :=
      integral_prod_symm _ (joint_fiber_integrable hA hε ho a hc ha hR hF)
    _ = ∫ y in B, marginalDensity A ε a y • fiberAverage A ε a F y := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => (fiber_weight_identity hA ε a F y).symm)
    _ = _ := (marginalWeight_integral hA hε ho a hc ha hR _).symm

variable [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

omit [IsFiniteMeasure (volume.restrict B)] in
theorem joint_marginal_mass_real :
    (jointWeight hA hε ho a hc ha hR).measure.real univ =
      (marginalWeight hA hε ho a hc ha hR).measure.real univ := by
  have h := joint_integral_eq_marginal_average hA hε ho a hc ha hR
    (F := fun _ => (1 : ℝ)) (integrable_const 1)
  simp only [fiberAverage, average_const hA, integral_const, smul_eq_mul, mul_one] at h
  exact h

end HotSpots.ConditionalKernel
