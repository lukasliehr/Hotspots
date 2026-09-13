import HotSpots.Foundations.IntervalCylinderTrace
import HotSpots.Foundations.IntervalQuadraticWeight
import HotSpots.Foundations.CylinderHalfWeights
import HotSpots.Foundations.RealDensityWeight
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-! The symmetric convex exponential-quadratic weight used for interval reflection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval WeightedSobolev

def symmetricPotential (a ε : ℝ) (z : Space 1) : ℝ := a * ‖z‖ + ε * ‖z‖ ^ 2

theorem symmetricPotential_continuous (a ε : ℝ) : Continuous (symmetricPotential a ε) :=
  (continuous_const.mul continuous_norm).add (continuous_const.mul (continuous_norm.pow 2))

theorem symmetricPotential_convex {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (A : ℝ) :
    ConvexOn ℝ (Cylinder.slab (-A) A (univ : Set (Space 0))) (symmetricPotential a ε) := by
  have hn := convexOn_norm (Cylinder.slab_convex (a := -A) (b := A) (convex_univ : Convex ℝ (univ : Set (Space 0))))
  exact (hn.smul ha).add ((hn.pow (fun _ _ => norm_nonneg _) 2).smul hε)

theorem symmetricSlab_norm_le {A : ℝ} {z : Space 1}
    (hz : z ∈ Cylinder.slab (-A) A (univ : Set (Space 0))) : ‖z‖ ≤ A := by
  rw [← RealLine.norm_coordinate, Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨hz.1.1.le, hz.1.2.le⟩

theorem symmetricPotential_bounds {A a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) {z : Space 1}
    (hz : z ∈ Cylinder.slab (-A) A (univ : Set (Space 0))) :
    0 ≤ symmetricPotential a ε z ∧ symmetricPotential a ε z ≤ a * A + ε * A ^ 2 := by
  have hn := symmetricSlab_norm_le hz
  have hsq := (sq_le_sq₀ (norm_nonneg z) ((norm_nonneg z).trans hn)).mpr hn
  exact ⟨by unfold symmetricPotential; positivity,
    add_le_add (mul_le_mul_of_nonneg_left hn ha) (mul_le_mul_of_nonneg_left hsq hε)⟩

theorem symmetricPotential_lipschitz {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    LipschitzOnWith ⟨a + 2 * ε * A, by positivity⟩ (symmetricPotential a ε)
      (Cylinder.slab (-A) A (univ : Set (Space 0))) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm]
  have hfac : symmetricPotential a ε x - symmetricPotential a ε y =
      (a + ε * (‖x‖ + ‖y‖)) * (‖x‖ - ‖y‖) := by unfold symmetricPotential; ring
  rw [hfac, abs_mul, abs_of_nonneg (show 0 ≤ a + ε * (‖x‖ + ‖y‖) by positivity)]
  have hc : a + ε * (‖x‖ + ‖y‖) ≤ a + 2 * ε * A := by
    nlinarith [mul_le_mul_of_nonneg_left (symmetricSlab_norm_le hx) hε,
      mul_le_mul_of_nonneg_left (symmetricSlab_norm_le hy) hε]
  exact mul_le_mul hc (abs_norm_sub_norm_le x y) (abs_nonneg _) (show 0 ≤ a + 2 * ε * A by positivity)

def symmetricWeight {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    Weight (Cylinder.slab (-A) A (univ : Set (Space 0))) :=
  continuousDensityWeight (Cylinder.slab_open isOpen_univ).measurableSet
    (fun z => Real.exp (-symmetricPotential a ε z))
    (Real.continuous_exp.comp (symmetricPotential_continuous a ε).neg).continuousOn
    (Real.exp_pos (-(a * A + ε * A ^ 2)))
    (fun z hz => Real.exp_le_exp.mpr (neg_le_neg (symmetricPotential_bounds ha hε hz).2))
    (fun z hz => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (symmetricPotential_bounds ha hε hz).1))

theorem symmetricWeight_density {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε) (z : Space 1) :
    ((symmetricWeight hA ha hε).density z : ℝ) = Real.exp (-symmetricPotential a ε z) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem symmetricWeight_reflection {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    (fun z => (symmetricWeight hA ha hε).density (Cylinder.reflection 0 z)) =ᵐ[
      volume.restrict (Cylinder.slab (-A) A (univ : Set (Space 0)))] (symmetricWeight hA ha hε).density := by
  apply Eventually.of_forall
  intro z
  apply NNReal.coe_injective
  simp only [symmetricWeight_density, symmetricPotential, (Cylinder.reflection 0).norm_map]

theorem symmetricWeight_positive_density {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    {z : Space 1} (hz : z ∈ Cylinder.domain A (univ : Set (Space 0))) :
    ((Cylinder.positiveWeight hA (symmetricWeight hA ha hε)).density z : ℝ) =
      density a ε (RealLine.coordinate z) := by
  change ((symmetricWeight hA ha hε).density z : ℝ) = _
  rw [symmetricWeight_density]
  have hn : ‖z‖ = RealLine.coordinate z := by
    have hz0 : 0 ≤ RealLine.coordinate z := hz.1.1.le
    rw [← RealLine.norm_coordinate, Real.norm_eq_abs, abs_of_nonneg hz0]
  unfold symmetricPotential density
  rw [hn]
  congr 1
  ring

end HotSpots.IntervalPerturbation
