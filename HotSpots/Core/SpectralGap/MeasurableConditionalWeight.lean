import HotSpots.Core.SpectralGap.ConditionalWeights

/-! The actual cylinder weight requires only measurable, bounded transverse drift. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

theorem jointDensity_aemeasurable {n : ℕ} {A ε : ℝ} {B : Set (Space n)}
    {a : Space n → ℝ} (ha : AEMeasurable a (volume.restrict B)) :
    AEMeasurable (jointDensity ε a) (volume.restrict (Cylinder.domain A B)) := by
  have htail : Measure.QuasiMeasurePreserving (fun z : Space (n + 1) => (Cylinder.coordinate n z).2)
      (volume.restrict (Cylinder.domain A B)) (volume.restrict B) :=
    Measure.quasiMeasurePreserving_snd.comp (Cylinder.coordinate_restrict A B).quasiMeasurePreserving
  have hac := ha.comp_quasiMeasurePreserving htail
  unfold jointDensity gaussianFactor IntervalPerturbation.density
  fun_prop

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hm : AEMeasurable a (volume.restrict B))
  (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)

def measurableJointWeight : WeightedSobolev.Weight (Cylinder.domain A B) :=
  BoundedWeight.ofReal (jointDensity ε a) (jointDensity_aemeasurable hm)
    (densityLower_pos A ε b R)
    ((ae_restrict_mem (Cylinder.domain_open ho).measurableSet).mono fun _ hz =>
      (jointDensity_bounds hA hε ha hR hz).1)
    ((ae_restrict_mem (Cylinder.domain_open ho).measurableSet).mono fun _ hz =>
      (jointDensity_bounds hA hε ha hR hz).2)

theorem measurableJointWeight_density :
    (fun z => ((measurableJointWeight hA hε ho a hm ha hR).density z : ℝ)) =ᵐ[
      volume.restrict (Cylinder.domain A B)] jointDensity ε a :=
  BoundedWeight.ofReal_density _ _ _ _ _

theorem measurableJointWeight_eq_jointWeight (hc : ContinuousOn a B) :
    measurableJointWeight hA hε ho a hm ha hR = jointWeight hA hε ho a hc ha hR := rfl

end HotSpots.ConditionalKernel
