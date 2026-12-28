import HotSpots.Core.Normalization.CoreNormalizationConvergence
import HotSpots.Core.Normalization.GaussianCylinderMass

/-! The positive profile deficit and its Gaussian mean, with the exact coefficient correction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold GaussianPairing
variable {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
  (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)

local instance deficit_reference_probability : IsProbabilityMeasure (referenceWeight D hn).measure :=
  @ProductCylinderWeight.productWeight_isProbability n 4 _
    (ProductCylinderWeight.intervalWeight IntervalBaseline.length_pos 2 (D / n)) (GaussianBall.ouWeight hn)
    inferInstance (GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn))

def deficitL2 (r : ℝ) : ScalarL2 (referenceWeight D hn) :=
  profileL2 D hn + r • FiniteMean.oneL2 (referenceWeight D hn).measure -
    scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val

theorem deficitL2_ae (r : ℝ) : deficitL2 hD hψ hb β hn u r =ᵐ[(referenceWeight D hn).measure]
    (fun z => CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) + r - u.value z) := by
  let P := profileL2 D hn
  let O := FiniteMean.oneL2 (referenceWeight D hn).measure
  let U := scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val
  filter_upwards [Lp.coeFn_sub (P + r • O) U, Lp.coeFn_add P (r • O), Lp.coeFn_smul r O,
    profileL2_ae D hn, FiniteMean.oneL2_ae (referenceWeight D hn).measure,
    referencePair_ae hD hψ hb β hn u] with z hsub hadd hsm hp ho hu
  change (P + r • O - U) z = _
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hp, ho, hu, mul_one]
  rfl

theorem deficit_gaussian_mean {r s : ℝ} (hr : 0 ≤ r)
    (hc : |coefficient hD hψ hb β hn u - 1| ≤ r) {v : ℝ≥0} (hv : 0 < v)
    (hs : inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
      (coefficient hD hψ hb β hn u • profileL2 D hn -
        scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val) ≤ s) :
    inner ℝ (cylinderDensity IntervalBaseline.length_pos (D / n) hn v)
      (deficitL2 hD hψ hb β hn u r) ≤ s + 2 * r := by
  let ρ : ScalarL2 (referenceWeight D hn) := cylinderDensity IntervalBaseline.length_pos (D / n) hn v
  let P := profileL2 D hn
  have hp : ∀ᵐ z ∂(referenceWeight D hn).measure, P z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [profileL2_ae D hn,
      (referenceWeight D hn).ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hp hz
    rw [show P z = CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) from hp]
    exact CoreMixed.profile_bounds IntervalBaseline.length_pos (D / n) (Ioo_subset_Icc_self hz.1)
  have hP0 : 0 ≤ inner ℝ ρ P := OrderL2.inner_nonneg ρ P
    (cylinderDensity_nonneg _ _ _ _) (hp.mono fun _ h => h.1)
  have hP1 : inner ℝ ρ P ≤ 1 := cylinderDensity_inner_le _ _ _ hv P zero_le_one (hp.mono fun _ h => h.2)
  have hO : inner ℝ ρ (FiniteMean.oneL2 (referenceWeight D hn).measure) ≤ 1 := by
    exact (cylinderDensity_inner_one IntervalBaseline.length_pos (D / n) hn hv).trans_le measureReal_le_one
  have hcoef : 1 - coefficient hD hψ hb β hn u ≤ r := by have hh := (abs_le.mp hc).1; linarith only [hh]
  have hcorr := (mul_le_mul_of_nonneg_right hcoef hP0).trans (mul_le_mul_of_nonneg_left hP1 hr)
  have hone := mul_le_mul_of_nonneg_left hO hr
  rw [inner_sub_right, real_inner_smul_right] at hs
  change inner ℝ ρ (P + r • FiniteMean.oneL2 (referenceWeight D hn).measure - _) ≤ _
  rw [inner_sub_right, inner_add_right, real_inner_smul_right]
  nlinarith only [hs, hcorr, hone]

end HotSpots.CoreNormalization
