import HotSpots.Core.SpectralGap.CoreMixedFluxIdentity
import HotSpots.Core.Normalization.CylinderHeatSuperEigen

/-! The actual core heat lies below the reference interval profile's exponential evolution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
namespace HotSpots.CoreMixed
open Cylinder WeightedSobolev

def excessReaction {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (a : Space n → ℝ)
    (z : Space (n + 1)) : ℝ :=
  (a (coordinate n z).2 - 2) * slope hA ε (axial n z)

theorem excessReaction_memLp {n : ℕ} {A b : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : Weight (domain A B)) (ε : ℝ)
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) :
    MemLp (excessReaction hA ε a) 2 W.measure := by
  have hg : MemLp (axialLift n (slope hA ε)) 2 W.measure :=
    W.memLp_iff.mpr (axialLift_memLp ho hb (slope_smooth hA ε).continuousOn)
  exact hg.mul' (coefficient_memLp ho hb W hm ha)

theorem profile_heat_rescaled {n : ℕ} {A b ε : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (W : Weight (domain A B)) {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)] ConditionalKernel.jointDensity ε a)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂W.measure, Real.exp (baseline hA ε * t) *
      mixedHeat hA ho hb hc hn W t.toNNReal (scalarMap W (test hA ho hb hc hn W ε).val) z ≤
        profile hA ε (axial n z) := by
  let u := test hA ho hb hc hn W ε
  let hr := excessReaction_memLp hA ho hb W ε hm ha
  let R : ScalarL2 W := hr.toLp (excessReaction hA ε a)
  have hR : ∀ᵐ z ∂W.measure, 0 ≤ R z := by
    filter_upwards [hr.coeFn_toLp,
      W.ae_iff.mpr (ae_restrict_mem (domain_open ho).measurableSet)] with z hz hzD
    rw [show R z = excessReaction hA ε a z from hz]
    exact mul_nonneg (sub_nonneg.mpr (ha _ hzD.2).1)
      (slope_positive hA ε ⟨hzD.1.1.le, hzD.1.2⟩).le
  have hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = inner ℝ (baseline hA ε • scalarMap W u.val + R) (scalarMap W v.val) := by
    intro v
    apply (integrated_flux_identity hA ho hb hc hn W hm ha hw v).trans
    symm
    rw [scalar_inner_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (baseline hA ε • scalarMap W u.val) R,
      Lp.coeFn_smul (baseline hA ε) (scalarMap W u.val), test_scalar hA ho hb hc hn W ε,
      hr.coeFn_toLp] with z hadd hsm hp hrz
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hp, hrz]
    rfl
  have hh := mixedHeat_superEigen_rescaled hA ho hb hc hn W (baseline hA ε) u R hu hR ht
  filter_upwards [hh, test_scalar hA ho hb hc hn W ε] with z hz hp
  rwa [hp] at hz

end HotSpots.CoreMixed
