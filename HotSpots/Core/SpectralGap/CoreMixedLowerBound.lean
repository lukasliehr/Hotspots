import HotSpots.Core.SpectralGap.CoreMixedFluxIdentity
import HotSpots.Spectrum.GroundState.FormNonnegativeGround
import HotSpots.Spectrum.GroundState.StrictSignInner

/-! The actual mixed cylinder ground lies above the baseline interval ground. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.CoreMixed

open Cylinder WeightedSobolev

variable {n : ℕ} {A b ε : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem test_scalar_positive :
    ∀ᵐ z ∂W.measure, 0 < scalarMap W (test hA ho hb hc hn W ε).val z := by
  filter_upwards [test_scalar hA ho hb hc hn W ε,
    W.ae_iff.mpr (ae_restrict_mem (domain_open ho).measurableSet)] with z hz hdom
  rw [hz]
  exact profile_positive hA ε ⟨hdom.1.1, hdom.1.2.le⟩

theorem test_pairing_positive (u : graph W) (hu : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W u z)
    (hne : scalarMap W u ≠ 0) :
    0 < inner ℝ (scalarMap W (test hA ho hb hc hn W ε).val) (scalarMap W u) :=
  OrderL2.inner_pos_of_pos_of_nonneg _ _ (test_scalar_positive hA ho hb hc hn W) hu hne

theorem test_energy_lower {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
      ConditionalKernel.jointDensity ε a) (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W u.val z) :
    baseline hA ε * inner ℝ (scalarMap W (test hA ho hb hc hn W ε).val) (scalarMap W u.val) ≤
      energy W (test hA ho hb hc hn W ε).val u.val := by
  have hf : MemLp (axialLift n (profile hA ε)) 2 W.measure :=
    W.memLp_iff.mpr (axialLift_memLp ho hb (profile_smooth hA ε).continuousOn)
  rw [test_pairing, ← integral_const_mul, integrated_flux_identity hA ho hb hc hn W hm ha hw u]
  apply integral_mono_ae ((hf.integrable_mul (Lp.memLp (scalarMap W u.val))).const_mul (baseline hA ε))
    (reaction_mul_integrable hA ho hb W ε hm ha u.val)
  filter_upwards [hu, W.ae_iff.mpr (ae_restrict_mem (domain_open ho).measurableSet)] with z huz hz
  have hp := mul_nonneg (sub_nonneg.mpr (ha _ hz.2).1)
    (slope_positive hA ε ⟨hz.1.1.le, hz.1.2⟩).le
  change 0 ≤ (a (coordinate n z).2 - 2) * slope hA ε (axial n z) at hp
  change baseline hA ε * (profile hA ε (axial n z) * scalarMap W u.val z) ≤
    (baseline hA ε * profile hA ε (axial n z) +
      (a (coordinate n z).2 - 2) * slope hA ε (axial n z)) * scalarMap W u.val z
  nlinarith [mul_nonneg hp huz]

theorem mixed_eigen_test_identity {μ : ℝ} {u : mixedSpace hA ho hb hc hn W}
    (heig : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) μ u) :
    energy W (test hA ho hb hc hn W ε).val u.val =
      μ * inner ℝ (scalarMap W (test hA ho hb hc hn W ε).val) (scalarMap W u.val) := by
  calc
    _ = energy W u.val (test hA ho hb hc hn W ε).val := energy_symm W _ _
    _ = μ * inner ℝ (scalarMap W u.val) (scalarMap W (test hA ho hb hc hn W ε).val) :=
      (mixed_variational_energy hA ho hb hc hn W u (test hA ho hb hc hn W ε)).symm.trans
        (heig.2 (test hA ho hb hc hn W ε))
    _ = _ := congrArg (fun r : ℝ => μ * r) (real_inner_comm _ _)

theorem mixed_ground_ge_baseline {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
      ConditionalKernel.jointDensity ε a) :
    baseline hA ε ≤ mixedValue hA ho hb hc hn W 0 := by
  obtain ⟨u, heig, hu⟩ := exists_nonnegative_mixed_ground hA ho hb hc hn W
  have hp := test_pairing_positive (ε := ε) hA ho hb hc hn W u.val hu heig.1
  have he := mixed_eigen_test_identity (ε := ε) hA ho hb hc hn W heig
  have hbnd := test_energy_lower hA ho hb hc hn W hm ha hw u hu
  exact (mul_le_mul_iff_left₀ hp).mp (hbnd.trans_eq he)

end HotSpots.CoreMixed
