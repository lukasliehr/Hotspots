import HotSpots.Regularity.BoundaryH2.BoundaryEnergyFields

/-! The commutator is controlled by the actual C1 coefficient bound and
the original weak gradient, uniformly in the nonzero difference step. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakDifference
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D S : Set (Space d)} {f : Space d → E}

theorem raw_continuousOn (hf : ContinuousOn f D) (v : Space d) (h : ℝ)
    (hSD : S ⊆ D) (hshift : S ⊆ Translation.domain (h • v) D) :
    ContinuousOn (raw v h f) S :=
  ((hf.comp (continuous_id.add continuous_const).continuousOn hshift).sub
    (hf.mono hSD)).const_smul h⁻¹

end HotSpots.WeakDifference

namespace HotSpots.BoundaryEnergy
open Rectangles WeakDifference
variable {n : ℕ} {s R h C : ℝ}

theorem coordinate_norm_one (a : Fin (n + 1)) : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one a

theorem coefficient_raw_bound (hs : 0 < s) (hsmall : s + |h| < R)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (halfBox n R)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ halfBox n R, ‖fderiv ℝ A x‖ ≤ C)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    ∀ x ∈ halfBox n s, ‖raw (EuclideanSpace.single a 1) h A x‖ ≤ C := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR) (fun _ => hsR)
  intro x hx
  simpa only [coordinate_norm_one, mul_one] using raw_norm_le (halfBox_open n R)
    (halfBox_convex n R) hA hC hb (EuclideanSpace.single a 1) h (hsub hx)
      (halfBox_shift hs hsmall a ha hx)

theorem commutator_memLp (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1))
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (halfBox n R)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ halfBox n R, ‖fderiv ℝ A x‖ ≤ C)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {Du : Space (n + 1) → Space (n + 1)} (hDu : MemLp Du 2 (volume.restrict (halfBox n R))) :
    MemLp (commutator η (EuclideanSpace.single a 1) h A Du) 2 (volume.restrict (halfBox n s)) := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR) (fun _ => hsR)
  have hm := (raw_continuousOn hA.continuousOn (EuclideanSpace.single a 1) h hsub
    (halfBox_shift hs hsmall a ha)).aestronglyMeasurable (μ := volume) (halfBox_open n s).measurableSet
  have hbound : ∀ᵐ x ∂volume.restrict (halfBox n s), ‖raw (EuclideanSpace.single a 1) h A x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (halfBox_open n s).measurableSet] with x hx
    exact coefficient_raw_bound hs hsmall hA hC hb a ha x hx
  have hop := L2Raw.operator_memLp hm (hDu.mono_measure (Measure.restrict_mono_set volume hsub)) hbound
  obtain ⟨B, hB⟩ := η.compact.exists_bound_of_continuous η.smooth.continuous
  exact L2Composition.bounded_smul_memLp η.smooth.continuous.aestronglyMeasurable hop
    (Eventually.of_forall hB)

theorem commutator_size_le (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hηb : ∀ x, |η x| ≤ 1)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    (hA : ContDiffOn ℝ 1 A (halfBox n R)) (hC : 0 ≤ C)
    (hb : ∀ x ∈ halfBox n R, ‖fderiv ℝ A x‖ ≤ C)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {Du : Space (n + 1) → Space (n + 1)} (hDu : MemLp Du 2 (volume.restrict (halfBox n R))) :
    L2Raw.size (volume.restrict (halfBox n s)) (commutator η (EuclideanSpace.single a 1) h A Du) ≤
      C * L2Raw.size (volume.restrict (halfBox n R)) Du := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR) (fun _ => hsR)
  have hDs := hDu.mono_measure (Measure.restrict_mono_set volume hsub)
  have he : L2Raw.size (volume.restrict (halfBox n s)) (commutator η (EuclideanSpace.single a 1) h A Du) ≤
      C * L2Raw.size (volume.restrict (halfBox n s)) Du := by
    apply L2Raw.size_le_mul hDs (commutator_memLp hs hsmall η hA hC hb a ha hDu) hC
    filter_upwards [ae_restrict_mem (halfBox_open n s).measurableSet] with x hx
    have hr := coefficient_raw_bound hs hsmall hA hC hb a ha x hx
    have hop := (raw (EuclideanSpace.single a 1) h A x).le_opNorm (Du x)
    have hnorm := hop.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg (Du x)))
    rw [commutator, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hηb x) hnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact he.trans (mul_le_mul_of_nonneg_left (L2Raw.restrict_size_le hsub hDu) hC)

end HotSpots.BoundaryEnergy
