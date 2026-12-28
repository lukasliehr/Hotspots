import HotSpots.Core.SpectralGap.ConditionalWeights
import HotSpots.Sobolev.Cylinder.CylinderHalfWeights

/-! The actual symmetric exponential-quadratic cylinder weight and its positive half. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.ConditionalKernel

open Cylinder

def fullDensity {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  gaussianFactor (coordinate n z).2 *
    IntervalPerturbation.density (a (coordinate n z).2) ε |(coordinate n z).1|

theorem fullDensity_pos {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) :
    0 < fullDensity ε a z := mul_pos (gaussianFactor_pos _) (IntervalPerturbation.density_pos _ _ _)

theorem fullDensity_continuousOn {n : ℕ} {A : ℝ} (ε : ℝ) {B : Set (Space n)}
    {a : Space n → ℝ} (ha : ContinuousOn a B) : ContinuousOn (fullDensity ε a) (slab (-A) A B) := by
  have hac : ContinuousOn (fun z : Space (n + 1) => a (coordinate n z).2) (slab (-A) A B) :=
    ha.comp (coordinate n).continuous.snd.continuousOn (fun z hz => hz.2)
  unfold fullDensity gaussianFactor IntervalPerturbation.density
  fun_prop

theorem fullDensity_bounds {n : ℕ} {A ε b R : ℝ} (hA : 0 < A) (hε : 0 ≤ ε)
    {B : Set (Space n)} {a : Space n → ℝ} (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hR : ∀ y ∈ B, ‖y‖ ≤ R) {z : Space (n + 1)} (hz : z ∈ slab (-A) A B) :
    densityLower A ε b R ≤ fullDensity ε a z ∧ fullDensity ε a z ≤ 1 := by
  have hx : |(coordinate n z).1| ∈ Icc 0 A := ⟨abs_nonneg _, (abs_lt.mpr hz.1).le⟩
  have hay := ha _ hz.2
  have ha0 : 0 ≤ a (coordinate n z).2 := (by norm_num : (0 : ℝ) ≤ 2).trans hay.1
  constructor
  · exact mul_le_mul (gaussianFactor_lower (hR _ hz.2)) (axial_density_lower hA hε hay hx)
      (Real.exp_pos _).le (gaussianFactor_pos _).le
  · exact (mul_le_mul (gaussianFactor_le_one _) (IntervalPerturbation.density_le_one ha0 hε hx.1)
      (IntervalPerturbation.density_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)

theorem fullDensity_reflection {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) :
    fullDensity ε a (reflection n z) = fullDensity ε a z := by
  simp only [fullDensity, reflection_apply, coordinate_point, abs_neg]

theorem fullDensity_positive_half {n : ℕ} {A : ℝ} {B : Set (Space n)} (ε : ℝ) (a : Space n → ℝ)
    {z : Space (n + 1)} (hz : z ∈ domain A B) : fullDensity ε a z = jointDensity ε a z := by
  rw [fullDensity, abs_of_pos hz.1.1]
  rfl

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)} (hA : 0 < A) (hε : 0 ≤ ε)
  (ho : IsOpen B) (a : Space n → ℝ) (hc : ContinuousOn a B)
  (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)

def fullWeight : WeightedSobolev.Weight (slab (-A) A B) :=
  WeightedSobolev.continuousDensityWeight (slab_open ho).measurableSet (fullDensity ε a)
    (fullDensity_continuousOn ε hc) (densityLower_pos A ε b R)
    (fun _ hz => (fullDensity_bounds hA hε ha hR hz).1)
    (fun _ hz => (fullDensity_bounds hA hε ha hR hz).2)

theorem fullWeight_real_density (z : Space (n + 1)) :
    ((fullWeight hA hε ho a hc ha hR).density z : ℝ) = fullDensity ε a z :=
  Real.coe_toNNReal _ (fullDensity_pos ε a z).le

theorem fullWeight_symmetry :
    (fun z => (fullWeight hA hε ho a hc ha hR).density (reflection n z)) =ᵐ[
      volume.restrict (slab (-A) A B)] (fullWeight hA hε ho a hc ha hR).density := by
  exact Eventually.of_forall fun z => congrArg Real.toNNReal (fullDensity_reflection ε a z)

theorem fullWeight_positive_density :
    (fun z => ((positiveWeight hA (fullWeight hA hε ho a hc ha hR)).density z : ℝ)) =ᵐ[
      volume.restrict (domain A B)] jointDensity ε a := by
  filter_upwards [ae_restrict_mem (domain_open ho).measurableSet] with z hz
  exact (fullWeight_real_density hA hε ho a hc ha hR z).trans (fullDensity_positive_half ε a hz)

end HotSpots.ConditionalKernel
