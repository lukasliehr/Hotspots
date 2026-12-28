import HotSpots.Regularity.Elliptic.ChartEllipticMatrix
import HotSpots.Regularity.DifferenceQuotients.ChartSupportedTest
import HotSpots.Regularity.BoundaryH2.BoundaryLocalizedIdentity

/-! Exact transport of the original full Neumann test identity. An arbitrary
H1 chart test may touch the physical boundary; compact scalar support avoids
only the artificial chart edges. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots
variable {d : ℕ}

def NeumannEquation (D : Set (Space d)) (w : Space d → ℝ)
    (Du : Space d → Space d) (F : Space d → ℝ) : Prop :=
  ∀ (φ : Space d → ℝ) (Dφ : Space d → Space d), HasH1Gradient D φ Dφ →
    (∫ x in D, inner ℝ (w x • Du x) (Dφ x)) = ∫ x in D, (w x * F x) * φ x

theorem SmoothVolumeChart.integral_on_image (T : SmoothVolumeChart d)
    (S : Set (Space d)) (f : Space d → ℝ) :
    (∫ x in T.homeomorph.symm ⁻¹' S, f x) = ∫ y in S, f (T.homeomorph y) := by
  have h := (VolumePullback.preserving_restrict T.homeomorph T.preserving
    (T.homeomorph.symm ⁻¹' S)).integral_comp T.homeomorph.measurableEmbedding f
  have he : T.homeomorph ⁻¹' (T.homeomorph.symm ⁻¹' S) = S := by
    ext x
    simp only [mem_preimage, Homeomorph.symm_apply_apply]
  rw [he] at h
  exact h.symm

theorem NeumannEquation.chart_test {D S Ω K : Set (Space d)}
    {w F φ : Space d → ℝ} {Du Dφ : Space d → Space d}
    (heq : NeumannEquation D w Du F) (T : SmoothVolumeChart d)
    (hS : IsOpen S) (hbS : Bornology.IsBounded S) (hφ : HasH1Gradient S φ Dφ)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hUD : T.homeomorph.symm ⁻¹' S ⊆ D)
    (hcover : D ∩ (T.homeomorph.symm ⁻¹' Ω) ⊆ T.homeomorph.symm ⁻¹' S)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hz : ∀ᵐ x ∂volume.restrict S, x ∉ K → φ x = 0) :
    (∫ x in S, inner ℝ (T.ellipticMatrix w x
      ((T.jacobian x).adjoint (Du (T.homeomorph x)))) (Dφ x)) =
      ∫ x in S, (w (T.homeomorph x) * F (T.homeomorph x)) * φ x := by
  let U := T.homeomorph.symm ⁻¹' S
  have hU : MeasurableSet U := (hS.preimage T.homeomorph.symm.continuous).measurableSet
  have htest := ChartTest.admissible T.homeomorph T.inverse_smooth T.inverse_preserving
    hS hbS hφ hΩ hbΩ hUD hcover hK hKΩ hz
  have he := heq (U.indicator (φ ∘ T.homeomorph.symm))
    (U.indicator (fun x => VolumePullback.field T.homeomorph.symm x (Dφ (T.homeomorph.symm x)))) htest
  have hi : (∫ x in D, (w x * F x) * U.indicator (φ ∘ T.homeomorph.symm) x) =
      ∫ x in U, (w x * F x) * φ (T.homeomorph.symm x) := by
    calc
      _ = ∫ x in D, U.indicator (fun y => (w y * F y) * φ (T.homeomorph.symm y)) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ U <;> simp [hx, Function.comp_def]
      _ = _ := by rw [integral_indicator hU, Measure.restrict_restrict_of_subset hUD]
  rw [BoundaryPDE.integral_inner_indicator hU hUD, hi] at he
  change (∫ x in T.homeomorph.symm ⁻¹' S, inner ℝ (w x • Du x)
    (VolumePullback.field T.homeomorph.symm x (Dφ (T.homeomorph.symm x)))) =
    (∫ x in T.homeomorph.symm ⁻¹' S, (w x * F x) * φ (T.homeomorph.symm x)) at he
  rw [T.integral_on_image S, T.integral_on_image S] at he
  simp only [Homeomorph.symm_apply_apply, real_inner_smul_left] at he
  calc
    _ = ∫ x in S, w (T.homeomorph x) * inner ℝ (Du (T.homeomorph x))
        ((T.inverseJacobian x).adjoint (Dφ x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => T.ellipticMatrix_pullback w x (Du (T.homeomorph x)) (Dφ x)
    _ = _ := he

end HotSpots
