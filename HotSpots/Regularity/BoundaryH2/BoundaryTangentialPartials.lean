import HotSpots.Regularity.BoundaryH2.BoundaryPDEData

/-! Actual tangential second weak derivatives are obtained from the uniform
cutoff energy estimate and the converse quotient criterion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryEnergy
open Rectangles WeakDifference L2Raw
variable {n : ℕ} {r s h : ℝ}

theorem raw_inner (v w : Space (n + 1)) (h : ℝ) (G : Space (n + 1) → Space (n + 1))
    (x : Space (n + 1)) :
    raw v h (fun y => inner ℝ w (G y)) x = inner ℝ w (raw v h G x) := by
  simp only [raw, real_inner_smul_right, inner_sub_right, smul_eq_mul]

theorem principal_coordinate_size_le (hrs : r ≤ s)
    (η : SmoothCutoff.Coefficient (n + 1))
    (hone : ∀ x ∈ halfBox n r, η x = 1) (v : Space (n + 1)) (h : ℝ)
    {Du : Space (n + 1) → Space (n + 1)}
    (hz : MemLp (raw v h Du) 2 (volume.restrict (halfBox n s))) (j : Fin (n + 1)) :
    size (volume.restrict (halfBox n r)) (raw v h (fun x => inner ℝ (EuclideanSpace.single j 1) (Du x))) ≤
      size (volume.restrict (halfBox n s)) (principal η v h Du) := by
  have hsub : halfBox n r ⊆ halfBox n s := box_subset (halfLower_antitone hrs) (fun _ => hrs)
  have hzr := hz.mono_measure (Measure.restrict_mono_set volume hsub)
  have hp := principal_memLp η v h hz
  have hpr := hp.mono_measure (Measure.restrict_mono_set volume hsub)
  have hq : MemLp (raw v h (fun x => inner ℝ (EuclideanSpace.single j 1) (Du x))) 2
      (volume.restrict (halfBox n r)) := by
    apply ((innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' hzr).ae_eq
    exact Eventually.of_forall fun x => (raw_inner v _ h Du x).symm
  have hb := size_le_mul hpr hq zero_le_one (show ∀ᵐ x ∂volume.restrict (halfBox n r),
      ‖raw v h (fun y => inner ℝ (EuclideanSpace.single j 1) (Du y)) x‖ ≤ 1 * ‖principal η v h Du x‖ from by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    rw [raw_inner, principal, hone x hx, one_smul, one_mul]
    simpa only [coordinate_norm_one, one_mul] using norm_inner_le_norm (𝕜 := ℝ)
      (EuclideanSpace.single j (1 : ℝ)) (raw v h Du x))
  rw [one_mul] at hb
  exact hb.trans (restrict_size_le hsub hp)

end HotSpots.BoundaryEnergy

namespace HotSpots.BoundaryPDE
open Rectangles WeakDifference L2Raw BoundaryEnergy
variable {n : ℕ} {r R : ℝ}

theorem Coefficients.tangential_partials (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Solution A, ∀ a : Fin (n + 1), a ≠ Fin.last n →
      ∀ j : Fin (n + 1), ∃ g : Lp ℝ 2 (volume.restrict (halfBox n r)),
        HasWeakPartial (halfBox n r) (EuclideanSpace.single a 1)
          (fun x => inner ℝ (EuclideanSpace.single j 1) (z.Du x)) g ∧ ‖g‖ ≤ K * z.sourceSize := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  obtain ⟨η, hη, hηrange, hone⟩ := exists_energy_cutoff (n := n) hrs
  have hηb : ∀ x, |η x| ≤ 1 := fun x => by rw [abs_of_nonneg (hηrange x).1]; exact (hηrange x).2
  have hone' : ∀ x ∈ halfBox n r, η x = 1 := by
    intro x hx
    apply hone x
    apply subset_closure
    rw [halfBox_eq_halfSpace_inter hr] at hx
    exact hx.2
  obtain ⟨B, hB, hBη⟩ := SmoothCutoff.gradient_bound η
  refine ⟨A.cutoffConstant B, A.cutoffConstant_nonneg hB, ?_⟩
  intro z a ha j
  let f := fun x => inner ℝ (EuclideanSpace.single j 1) (z.Du x)
  have hf : MemLp f 2 (volume.restrict (halfBox n R)) :=
    (innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' z.weak.2.1
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have hbound : ∀ h : ℝ, 0 < h → h < R - s →
      ‖L2Translation.domainDifference (halfBox n r) (halfBox_open n R).measurableSet (hf.toLp f)
        (EuclideanSpace.single a 1) h‖ ≤ A.cutoffConstant B * z.sourceSize := by
    intro h hh hsmall
    have hhs : s + |h| < R := by rw [abs_of_pos hh]; linarith
    have hhr : r + |h| < R := by linarith
    have hhe := L2Translation.domainDifference_raw_ae (halfBox_open n R).measurableSet hf
      (EuclideanSpace.single a 1) h hsub (halfBox_shift hr hhr a ha)
    rw [← size_lp, size_congr hhe]
    have hsubS : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR.le) (fun _ => hsR.le)
    have hz := raw_memLp_on (EuclideanSpace.single a 1) h hsubS (halfBox_shift hs hhs a ha) z.weak.2.1
    exact (principal_coordinate_size_le hrs.le η hone' _ h hz j).trans
      (z.cutoff_bound hs hhs hh.ne' η hη hηb hB hBη a ha)
  obtain ⟨g, hg, hgn⟩ := halfBox_difference_converse hr hrR.le (hf.toLp f) a (sub_pos.mpr hsR) hbound
  exact ⟨g, hg.congr (ae_restrict_of_ae_restrict_of_subset hsub hf.coeFn_toLp) EventuallyEq.rfl, hgn⟩

end HotSpots.BoundaryPDE
