import HotSpots.Regularity.BoundaryH2.BoundaryCoefficientNorm
import HotSpots.Regularity.BoundaryH2.InteriorGeometry

/-! C1 commutator estimates on the full box in every coordinate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorEnergy
open Rectangles WeakDifference BoundaryEnergy
variable {n : ℕ} {s R h C : ℝ}

theorem coefficient_raw_bound (hs : 0 < s) (hsmall : s + |h| < R)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (interiorBox n R)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ interiorBox n R, ‖fderiv ℝ A x‖ ≤ C)
    (a : Fin (n + 1)) :
    ∀ x ∈ interiorBox n s, ‖raw (EuclideanSpace.single a 1) h A x‖ ≤ C := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  intro x hx
  simpa only [coordinate_norm_one, mul_one] using raw_norm_le (interiorBox_open n R)
    (interiorBox_convex n R) hA hC hb (EuclideanSpace.single a 1) h (hsub hx)
      (interiorBox_shift hs hsmall a hx)

theorem commutator_memLp (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1))
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (interiorBox n R)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ interiorBox n R, ‖fderiv ℝ A x‖ ≤ C)
    (a : Fin (n + 1))
    {Du : Space (n + 1) → Space (n + 1)} (hDu : MemLp Du 2 (volume.restrict (interiorBox n R))) :
    MemLp (commutator η (EuclideanSpace.single a 1) h A Du) 2 (volume.restrict (interiorBox n s)) := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  have hm := (raw_continuousOn hA.continuousOn (EuclideanSpace.single a 1) h hsub
    (interiorBox_shift hs hsmall a)).aestronglyMeasurable (μ := volume) (interiorBox_open n s).measurableSet
  have hbound : ∀ᵐ x ∂volume.restrict (interiorBox n s), ‖raw (EuclideanSpace.single a 1) h A x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (interiorBox_open n s).measurableSet] with x hx
    exact coefficient_raw_bound hs hsmall hA hC hb a x hx
  have hop := L2Raw.operator_memLp hm (hDu.mono_measure (Measure.restrict_mono_set volume hsub)) hbound
  obtain ⟨B, hB⟩ := η.compact.exists_bound_of_continuous η.smooth.continuous
  exact L2Composition.bounded_smul_memLp η.smooth.continuous.aestronglyMeasurable hop
    (Eventually.of_forall hB)

theorem commutator_size_le (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hηb : ∀ x, |η x| ≤ 1)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (interiorBox n R)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ interiorBox n R, ‖fderiv ℝ A x‖ ≤ C)
    (a : Fin (n + 1))
    {Du : Space (n + 1) → Space (n + 1)} (hDu : MemLp Du 2 (volume.restrict (interiorBox n R))) :
    L2Raw.size (volume.restrict (interiorBox n s)) (commutator η (EuclideanSpace.single a 1) h A Du) ≤
      C * L2Raw.size (volume.restrict (interiorBox n R)) Du := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  have hDs := hDu.mono_measure (Measure.restrict_mono_set volume hsub)
  have he : L2Raw.size (volume.restrict (interiorBox n s)) (commutator η (EuclideanSpace.single a 1) h A Du) ≤
      C * L2Raw.size (volume.restrict (interiorBox n s)) Du := by
    apply L2Raw.size_le_mul hDs (commutator_memLp hs hsmall η hA hC hb a hDu) hC
    filter_upwards [ae_restrict_mem (interiorBox_open n s).measurableSet] with x hx
    have hr := coefficient_raw_bound hs hsmall hA hC hb a x hx
    have hop := (raw (EuclideanSpace.single a 1) h A x).le_opNorm (Du x)
    have hnorm := hop.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg (Du x)))
    rw [BoundaryEnergy.commutator, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hηb x) hnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact he.trans (mul_le_mul_of_nonneg_left (L2Raw.restrict_size_le hsub hDu) hC)

end HotSpots.InteriorEnergy
