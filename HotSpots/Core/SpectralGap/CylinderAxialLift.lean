import HotSpots.Core.SpectralGap.LocalClassicalGradient
import HotSpots.Sobolev.Cylinder.CylinderWeightedTrace

/-! Lift a closed-interval C1 function to the actual cylinder weak-gradient space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff NNReal ENNReal

namespace HotSpots.Cylinder

def axialLift (n : ℕ) (φ : ℝ → ℝ) (z : Space (n + 1)) : ℝ := φ (axial n z)

def axialGradient (n : ℕ) (g : ℝ → ℝ) (z : Space (n + 1)) : Space (n + 1) :=
  g (axial n z) • axis n

theorem axis_norm (n : ℕ) : ‖axis n‖ = 1 := by
  have h := norm_sq_split n (axis n)
  simp only [axis, coordinate_point, norm_one, norm_zero, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  change ‖axis n‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg (axis n)]

theorem axialGradient_norm (n : ℕ) (g : ℝ → ℝ) (z : Space (n + 1)) :
    ‖axialGradient n g z‖ = |g (axial n z)| := by
  rw [axialGradient, norm_smul, axis_norm, mul_one, Real.norm_eq_abs]

theorem closure_axial_mem {n : ℕ} {A : ℝ} {B : Set (Space n)}
    {z : Space (n + 1)} (hz : z ∈ closure (domain A B)) : axial n z ∈ Icc 0 A := by
  have hs : domain A B ⊆ (axial n) ⁻¹' Icc 0 A := fun x hx => Ioo_subset_Icc_self hx.1
  exact closure_minimal hs (isClosed_Icc.preimage (axial n).continuous) hz

theorem axialLift_continuousOn_closure {n : ℕ} {A : ℝ} {B : Set (Space n)}
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 A)) :
    ContinuousOn (axialLift n φ) (closure (domain A B)) :=
  hφ.comp (axial n).continuous.continuousOn (fun _ hz => closure_axial_mem hz)

theorem axialLift_hasFDerivAt {n : ℕ} {φ g : ℝ → ℝ} {z : Space (n + 1)}
    (hφ : HasDerivAt φ (g (axial n z)) (axial n z)) :
    HasFDerivAt (axialLift n φ) (g (axial n z) • axial n) z := by
  exact hφ.comp_hasFDerivAt z (axial n).hasFDerivAt

theorem axialLift_gradient {n : ℕ} {φ g : ℝ → ℝ} {z : Space (n + 1)}
    (hφ : HasDerivAt φ (g (axial n z)) (axial n z)) :
    gradient (axialLift n φ) z = axialGradient n g z := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (axialLift_hasFDerivAt hφ).fderiv]
  simp only [axialGradient, real_inner_smul_left, smul_apply, smul_eq_mul]
  rw [← real_inner_comm (axis n) v, inner_axis]

theorem axialLift_memLp {n : ℕ} {A : ℝ} {B : Set (Space n)} (ho : IsOpen B)
    (hb : Bornology.IsBounded B) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 A)) :
    MemLp (axialLift n φ) 2 (volume.restrict (domain A B)) := by
  let : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  have hc : ContinuousOn (axialLift n φ) (domain A B) :=
    hφ.comp (axial n).continuous.continuousOn (fun _ hz => Ioo_subset_Icc_self hz.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  exact MemLp.of_bound (hc.aestronglyMeasurable (domain_open ho).measurableSet) M
    ((ae_restrict_mem (domain_open ho).measurableSet).mono fun z hz => hM _ (Ioo_subset_Icc_self hz.1))

theorem axialGradient_memLp {n : ℕ} {A : ℝ} {B : Set (Space n)} (ho : IsOpen B)
    (hb : Bornology.IsBounded B) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 A)) :
    MemLp (axialGradient n g) 2 (volume.restrict (domain A B)) := by
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis n)).comp_memLp' (axialLift_memLp ho hb hg)

theorem axialLift_hasH1Gradient {n : ℕ} {A : ℝ} {B : Set (Space n)} (ho : IsOpen B)
    (hb : Bornology.IsBounded B) {φ g : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hd : ∀ x ∈ Ioo 0 A, HasDerivAt φ (g x) x) :
    HasH1Gradient (domain A B) (axialLift n φ) (axialGradient n g) := by
  have he : gradient (axialLift n φ) =ᵐ[volume.restrict (domain A B)] axialGradient n g :=
    (ae_restrict_mem (domain_open ho).measurableSet).mono fun z hz => axialLift_gradient (hd _ hz.1)
  have hh := hasH1Gradient_of_differentiableOn (domain_open ho)
    (fun z hz => (axialLift_hasFDerivAt (hd _ hz.1)).differentiableAt.differentiableWithinAt)
    (axialLift_memLp ho hb hφ) ((axialGradient_memLp ho hb hg).ae_eq he.symm)
  exact hh.congr EventuallyEq.rfl he

end HotSpots.Cylinder
