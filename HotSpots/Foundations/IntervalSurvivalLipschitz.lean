import HotSpots.Foundations.IntervalCylinderLipschitz
import HotSpots.Foundations.IntervalSymmetricPotential
import HotSpots.Foundations.CylinderHeatEqualMeasure
import HotSpots.Foundations.CylinderOddHeatLipschitz

/-! The sharp interval survival Lipschitz estimate, for the actual semigroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval WeightedSobolev RealLine
variable {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε)

theorem symmetricWeight_positive_measure :
    (cylinderWeight (boundedDensity hA a ε)).measure =
      (Cylinder.positiveWeight hA (symmetricWeight hA ha hε)).measure := by
  apply BoundedWeight.measure_eq_of_real_density
  filter_upwards [ae_restrict_mem (Cylinder.domain_open isOpen_univ).measurableSet] with z hz
  rw [symmetricWeight_positive_density hA ha hε hz]
  rw [cylinderWeight, Weight.castDomain_density]
  change (Real.toNNReal (density a ε (coordinate z)) : ℝ) = density a ε (coordinate z)
  exact Real.coe_toNNReal _ (density_pos a ε _).le

include ha hε in
theorem survival_lipschitz (t : ℝ≥0) (ht : 0 < t) :
    LipschitzOnWith ⟨1 / Real.sqrt (2 * (t : ℝ)), by positivity⟩
      (survivalValue hA (boundedDensity hA a ε) t ht) (Icc 0 A) := by
  let W := boundedDensity hA a ε
  let V := cylinderWeight W
  let H := Cylinder.positiveWeight hA (symmetricWeight hA ha hε)
  let f : ScalarL2 W := FiniteMean.oneL2 W.measure
  let g : ScalarL2 V := castScalar (domain_eq_zeroCylinder A) W f
  have hg : ∀ᵐ x ∂V.measure, ‖g x‖ ≤ 1 := by
    have hh : ∀ᵐ x ∂W.measure, ‖g x‖ ≤ 1 := by
      filter_upwards [FiniteMean.oneL2_ae W.measure] with x hx
      change ‖castScalar (domain_eq_zeroCylinder A) W f x‖ ≤ 1
      rw [castScalar_apply]
      simpa only [f, hx, norm_one] using (le_rfl : (1 : ℝ) ≤ 1)
    simpa only [V, cylinderWeight, Weight.castDomain_measure] using hh
  have hgh : ∀ᵐ x ∂H.measure, ‖V.changeL2 H g x‖ ≤ 1 := by
    filter_upwards [V.changeL2_ae H g, H.ae_iff.mpr (V.ae_iff.mp hg)] with x hx hg
    simpa only [hx] using hg
  obtain ⟨F, hF, hb, he⟩ := Cylinder.mixedHeat_closure_lipschitz hA isOpen_univ
    zero_transverse_bounded convex_univ univ_nonempty (symmetricWeight hA ha hε)
    (symmetricWeight_reflection hA ha hε) (symmetricPotential_lipschitz hA ha hε)
    (symmetricPotential_convex ha hε A) (Eventually.of_forall (symmetricWeight_density hA ha hε))
    t ht (V.changeL2 H g) zero_le_one hgh
  have hheat := Cylinder.mixedHeat_equalMeasure hA isOpen_univ zero_transverse_bounded
    convex_univ univ_nonempty V H (symmetricWeight_positive_measure hA ha hε) t g
  rw [← hheat] at he
  have heV : Cylinder.mixedHeat hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty V t g
      =ᵐ[V.measure] F := V.ae_iff.mpr (H.ae_iff.mp ((V.changeL2_ae H _).symm.trans he))
  exact mixedHeatValue_lipschitz_of_cylinder hA W t ht f ⟨F, hF, hb, heV⟩

end HotSpots.IntervalPerturbation
