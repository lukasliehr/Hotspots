import HotSpots.Core.Normalization.ProductProbabilityWeight
import HotSpots.Core.ProductMixing.GaussianBallGeometry
import HotSpots.Core.SpectralGap.ConditionalDensities
import HotSpots.Barrel.RadialSpectrum.WeightRelativeDensity

/-! Exact reference product density and the exceptional axial weight ratio. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreProduct
open WeightedSobolev ProductCylinderWeight IntervalPerturbation
variable {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)

def weight : Weight (Cylinder.domain A (ball (0 : Space n) R)) :=
  productWeight (probabilityWeight hA 2 ε) (GaussianBall.weight n hn hR)

def normalization (_hn : 0 < n) (_hR : 0 < R) : ℝ :=
  (boundedDensity hA 2 ε).measure.real univ * GaussianBall.normalization n R

theorem normalization_pos : 0 < normalization hA ε hn hR :=
  mul_pos (BoundedWeight.mass_real_pos _ (domain_measure_ne_zero hA)) (GaussianBall.normalization_pos hn hR)

instance weight_probability : IsProbabilityMeasure (weight hA ε hn hR).measure := by
  unfold weight
  exact productWeight_isProbability _ _

theorem weight_density : (fun z => ((weight hA ε hn hR).density z : ℝ)) =ᵐ[
    volume.restrict (Cylinder.domain A (ball (0 : Space n) R))]
    fun z => (normalization hA ε hn hR)⁻¹ * ConditionalKernel.jointDensity ε (fun _ => 2) z := by
  have hi : (fun x => ((boundedDensity hA 2 ε).density x : ℝ)) =ᵐ[volume.restrict (Interval.domain A)]
      fun x => density 2 ε (RealLine.coordinate x) :=
    Interval.continuousWeight_density hA (density 2 ε) (density_smooth 2 ε).continuous.continuousOn
      (fun x _ => density_pos 2 ε x)
  have hi' := (coordinate_restrict A (ball (0 : Space n) R)).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Interval.domain A))
      (ν := volume.restrict (ball (0 : Space n) R))).ae hi)
  filter_upwards [hi'] with z hz
  change ((probabilityWeight hA 2 ε).density (coordinate n z).1 : ℝ) *
    ((GaussianBall.weight n hn hR).density (coordinate n z).2 : ℝ) = _
  rw [probabilityWeight, BoundedWeight.normalize_density, hz, GaussianBall.weight_real_density]
  simp only [normalization, mul_inv_rev, GaussianBall.normalizedDensity, GaussianBall.density,
    ConditionalKernel.jointDensity, ConditionalKernel.gaussianFactor, coordinate_apply,
    RealLine.coordinate_point]
  ring

def ratio (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  Real.exp (-(a (Cylinder.coordinate n z).2 - 2) * (Cylinder.coordinate n z).1)

theorem ratio_density (a : Space n → ℝ) (z : Space (n + 1)) :
    ratio a z * ConditionalKernel.jointDensity ε (fun _ => 2) z =
      ConditionalKernel.jointDensity ε a z := by
  unfold ratio ConditionalKernel.jointDensity density
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem ratio_bounds {a : Space n → ℝ} (ha : ∀ y ∈ ball (0 : Space n) R, 2 ≤ a y)
    {z : Space (n + 1)} (hz : z ∈ Cylinder.domain A (ball (0 : Space n) R)) :
    ratio a z ∈ Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (ha _ hz.2))) hz.1.1.le

theorem ratio_eq_one {a : Space n → ℝ} {z : Space (n + 1)}
    (hz : a (Cylinder.coordinate n z).2 = 2) : ratio a z = 1 := by
  simp only [ratio, hz, sub_self, neg_zero, zero_mul, Real.exp_zero]

theorem weighted_integral (W : Weight (Cylinder.domain A (ball (0 : Space n) R)))
    {a : Space n → ℝ}
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (Cylinder.domain A (ball (0 : Space n) R))]
      ConditionalKernel.jointDensity ε a) (F : Space (n + 1) → ℝ) :
    (∫ z, ratio a z * F z ∂(weight hA ε hn hR).measure) =
      (normalization hA ε hn hR)⁻¹ * ∫ z, F z ∂W.measure := by
  rw [BoundedWeight.integral_density, BoundedWeight.integral_density, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weight_density hA ε hn hR, hw] with z hz hwz
  change ((weight hA ε hn hR).density z : ℝ) * (ratio a z * F z) =
    (normalization hA ε hn hR)⁻¹ * ((W.density z : ℝ) * F z)
  rw [hz, hwz, ← ratio_density ε a z]
  ring

end HotSpots.CoreProduct
