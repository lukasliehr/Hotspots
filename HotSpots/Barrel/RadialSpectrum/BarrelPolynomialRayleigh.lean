import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialGeometry
import HotSpots.Barrel.RadialSpectrum.BarrelLiftRayleigh
import HotSpots.Sobolev.WeakGradient.ChangingDensityLimits
import HotSpots.Core.SpectralGap.WeightedEigenEnergy
import HotSpots.Core.SpectralGap.WeightedGraphMean

/-! The lifted test on the actual polynomial barrels proves the variational
upper bound. Changing density estimates supply both numerator and denominator. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)

def firstVector : graph B.weight := Variational.formVector (scalarMap B.weight) B.spectrum 1

theorem firstVector_eigen : IsFormEigenfunction B.weight B.value B.firstVector :=
  Variational.formVector_eigen _ _ _

theorem firstVector_unit : ‖scalarMap B.weight B.firstVector‖ = 1 := by
  change ‖scalarMap B.weight (Variational.formVector (scalarMap B.weight) B.spectrum 1)‖ = 1
  rw [Variational.formVector_scalar]
  exact B.spectrum.basis.orthonormal.norm_eq_one 1

theorem firstVector_mean : ∫ x, scalarMap B.weight B.firstVector x ∂B.weight.measure = 0 := by
  let := bounded_domain_finite B.domain.2.2.1
  rw [← meanMap_probability]
  exact form_eigen_mean_zero B.weight B.value_pos.ne' B.firstVector_eigen

theorem firstVector_energy : energy B.weight B.firstVector B.firstVector = B.value := by
  rw [form_eigen_energy B.weight B.firstVector_eigen, B.firstVector_unit, one_pow, mul_one]

variable (p : ℕ → ℕ) (hp : ∀ j, 0 < p j) (hMp : ∀ j, 2 * B.M < (p j : ℝ))
  (ht : Tendsto p atTop atTop)

include ht in
theorem polynomial_variance_limit : Tendsto (fun j => ProbabilityVariance.variance
    (B.polynomial (p j) (hp j) (hMp j)).measure (scalarMap B.weight B.firstVector)) atTop (𝓝 1) := by
  let r := fun j => B.relative (p j) (hp j) (hMp j)
  have hr := fun j => B.relative_measurable (p j) (hp j) (hMp j)
  have hd := B.densityError_tendsto.comp ht
  have hclose : ∀ᶠ j in atTop, 0 ≤ B.densityError (p j) ∧
      ∀ᵐ x ∂B.weight.measure, |(r j x : ℝ) - 1| ≤ B.densityError (p j) :=
    Eventually.of_forall fun j => ⟨B.densityError_nonneg _, B.relative_close _ _ _⟩
  have hs := DensityPerturbation.changing_square r hr hd hclose
    (tendsto_const_nhds (x := scalarMap B.weight B.firstVector))
  have hm := DensityPerturbation.changing_mean r hr hd hclose
    (tendsto_const_nhds (x := scalarMap B.weight B.firstVector))
  have he : ∫ x, scalarMap B.weight B.firstVector x ^ 2 ∂B.weight.measure = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) B.firstVector_unit
    simpa only [BoundedWeight.l2_norm_sq_integral, Real.norm_eq_abs, sq_abs, one_pow] using h
  have h := hs.sub (hm.pow 2)
  simpa only [r, B.relative_measure, he, B.firstVector_mean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    ProbabilityVariance.variance] using h

include ht in
theorem polynomial_energy_limit : Tendsto (fun j => ∫ x,
    ‖gradientMap B.weight B.firstVector x‖ ^ 2 ∂(B.polynomial (p j) (hp j) (hMp j)).measure)
    atTop (𝓝 B.value) := by
  have h := DensityPerturbation.changing_norm_square (fun j => B.relative (p j) (hp j) (hMp j))
    (fun j => B.relative_measurable _ _ _) (B.densityError_tendsto.comp ht)
    (Eventually.of_forall fun j => ⟨B.densityError_nonneg _, B.relative_close _ _ _⟩)
    (tendsto_const_nhds (x := gradientMap B.weight B.firstVector))
  have he : (∫ x, ‖gradientMap B.weight B.firstVector x‖ ^ 2 ∂B.weight.measure) = B.value := by
    simpa only [energy_integral, real_inner_self_eq_norm_sq] using B.firstVector_energy
  simpa only [B.relative_measure, he] using h

theorem polynomial_rayleigh_test {T : ℝ} (hT : 0 < T) (j : ℕ) :
    B.barrelValue hT (p j) (hp j) (hMp j) * ProbabilityVariance.variance
      (B.polynomial (p j) (hp j) (hMp j)).measure (scalarMap B.weight B.firstVector) ≤
        ∫ x, ‖gradientMap B.weight B.firstVector x‖ ^ 2
          ∂(B.polynomial (p j) (hp j) (hMp j)).measure := by
  let V := B.polynomial (p j) (hp j) (hMp j)
  let W := B.barrelWeight hT (p j) (hp j) (hMp j)
  let u := changeWeight B.weight V B.firstVector
  let := bounded_domain_finite (B.barrel_domain hT (p j) (hp j) (hMp j)).2.2.1
  have h := baseLift_rayleigh V W (B.barrel_marginal hT (p j) (hp j) (hMp j))
    (B.polynomial_smooth _ _ _) (B.barrel_domain hT (p j) (hp j) (hMp j)).2.1
    (B.barrel_domain hT (p j) (hp j) (hMp j)).2.2.2.isPreconnected
    (B.barrelSpectrum hT (p j) (hp j) (hMp j)) (B.barrelSpectrum_zero hT (p j) (hp j) (hMp j)) u
  have hs := changeWeight_scalar_ae B.weight V B.firstVector
  have hG := changeWeight_gradient_ae B.weight V B.firstVector
  have hv := ProbabilityVariance.variance_congr hs
  have he : energy V u u = ∫ x, ‖gradientMap B.weight B.firstVector x‖ ^ 2 ∂V.measure := by
    rw [energy_integral]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    change inner ℝ (gradientMap V (changeWeight B.weight V B.firstVector) x)
      (gradientMap V (changeWeight B.weight V B.firstVector) x) = _
    rw [hx, real_inner_self_eq_norm_sq]
  rw [hv, he] at h
  exact h

include ht in
theorem barrel_value_upper {T : ℝ} (hT : 0 < T) :
    ∀ ε > 0, ∀ᶠ j in atTop, B.barrelValue hT (p j) (hp j) (hMp j) < B.value + ε := by
  let a := fun j => ∫ x, ‖gradientMap B.weight B.firstVector x‖ ^ 2
    ∂(B.polynomial (p j) (hp j) (hMp j)).measure
  let b := fun j => ProbabilityVariance.variance (B.polynomial (p j) (hp j) (hMp j)).measure
    (scalarMap B.weight B.firstVector)
  have ha : Tendsto a atTop (𝓝 B.value) := B.polynomial_energy_limit p hp hMp ht
  have hb : Tendsto b atTop (𝓝 1) := B.polynomial_variance_limit p hp hMp ht
  have hq : Tendsto (fun j => a j / b j) atTop (𝓝 B.value) := by
    have h := ha.div hb one_ne_zero
    change Tendsto (fun j => a j / b j) atTop (𝓝 (B.value / 1)) at h
    simpa only [div_one] using h
  intro ε hε
  filter_upwards [hq.eventually (eventually_lt_nhds (lt_add_of_pos_right B.value hε)),
    hb.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with j hj hjb
  exact ((le_div_iff₀ hjb).mpr (B.polynomial_rayleigh_test p hp hMp hT j)).trans_lt hj

end HotSpots.Barrel.PolynomialBase
