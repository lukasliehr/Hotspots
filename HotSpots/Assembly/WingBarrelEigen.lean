import HotSpots.Assembly.WingBarrelBase
import HotSpots.Wings.SpectralLimit.WeightedProbabilityEigen

/-! Transport the actual probability-unit wing eigenfunction to its barrel base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Wing
open WeightedSobolev
variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  {ell : ℝ} (B : Barrel.PolynomialBase (domain n m))
  (hw : B.weight = probabilityWeight hc hm hM hn hE ell)
  (hv : B.value = firstValue hc hm hM hn hE ell)
include hw hv

theorem barrel_eigen_transport
    (u : graph (weight hc hm hM hn hE ell))
    (hu : IsFormEigenfunction (weight hc hm hM hn hE ell) (firstValue hc hm hM hn hE ell) u)
    (hunit : (∫ z, scalarMap (weight hc hm hM hn hE ell) u z ^ 2 ∂probability hc hm hM hn hE ell) = 1)
    (hsimple : Module.finrank ℝ (Variational.formEigenspace
      (scalarMap (weight hc hm hM hn hE ell)) (firstValue hc hm hM hn hE ell)) = 1)
    {f : Space (n + 1) → ℝ}
    (hrep : scalarMap (weight hc hm hM hn hE ell) u =ᵐ[(weight hc hm hM hn hE ell).measure] f) :
    ∃ v : graph B.weight,
      IsFormEigenfunction B.weight B.value v ∧ ‖scalarMap B.weight v‖ = 1 ∧
      Module.finrank ℝ (Variational.formEigenspace (scalarMap B.weight) B.value) = 1 ∧
      scalarMap B.weight v =ᵐ[B.weight.measure] f := by
  let W := weight hc hm hM hn hE ell
  have he : ∀ μ g, Weighted.IsEigenfunction W μ g ↔ Weighted.IsEigenfunction B.weight μ g := by
    intro μ g
    rw [hw]
    exact (Weighted.isEigenfunction_normalize_iff _ _).symm
  let v := changeWeight W B.weight u
  have hchange : scalarMap B.weight v =ᵐ[B.weight.measure] scalarMap W u :=
    changeWeight_scalar_ae W B.weight u
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    exact formEigen_transport W B.weight (domain_open n m) he hu
  · have hs : (∫ z, scalarMap B.weight v z ^ 2 ∂B.weight.measure) = 1 := by
      calc
        _ = ∫ z, scalarMap W u z ^ 2 ∂B.weight.measure :=
          integral_congr_ae (hchange.fun_comp (fun r : ℝ => r ^ 2))
        _ = 1 := by rw [hw]; exact hunit
    have hid : (∫ z, scalarMap B.weight v z ^ 2 ∂B.weight.measure) = ‖scalarMap B.weight v‖ ^ 2 := by
      simpa only [pow_two] using (scalar_inner_integral B.weight
        (scalarMap B.weight v) (scalarMap B.weight v)).symm.trans (real_inner_self_eq_norm_mul_norm _)
    rw [hid] at hs
    nlinarith [norm_nonneg (scalarMap B.weight v)]
  · rw [hv, ← eigenspace_finrank_transport W B.weight (domain_open n m) he]
    exact hsimple
  · exact hchange.trans (B.weight.ae_iff.mpr (W.ae_iff.mp hrep))

end HotSpots.Wing
