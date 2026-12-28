import HotSpots.Regularity.BoundaryH2.InteriorPDEData
import HotSpots.Regularity.BoundaryH2.BoundaryTangentialPartials
import HotSpots.Regularity.DifferenceQuotients.BoxDerivativePatching

/-! Actual interior second weak derivatives in all coordinate directions
from the uniform quotient bound and the converse quotient criterion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorEnergy
open Rectangles WeakDifference L2Raw BoundaryEnergy
variable {n : ℕ} {r s h : ℝ}

theorem principal_coordinate_size_le (hrs : r ≤ s)
    (η : SmoothCutoff.Coefficient (n + 1))
    (hone : ∀ x ∈ interiorBox n r, η x = 1) (v : Space (n + 1)) (h : ℝ)
    {Du : Space (n + 1) → Space (n + 1)}
    (hz : MemLp (raw v h Du) 2 (volume.restrict (interiorBox n s))) (j : Fin (n + 1)) :
    size (volume.restrict (interiorBox n r)) (raw v h (fun x => inner ℝ (EuclideanSpace.single j 1) (Du x))) ≤
      size (volume.restrict (interiorBox n s)) (principal η v h Du) := by
  have hsub : interiorBox n r ⊆ interiorBox n s := box_subset (interiorLower_antitone hrs) (fun _ => hrs)
  have hzr := hz.mono_measure (Measure.restrict_mono_set volume hsub)
  have hp := principal_memLp η v h hz
  have hpr := hp.mono_measure (Measure.restrict_mono_set volume hsub)
  have hq : MemLp (raw v h (fun x => inner ℝ (EuclideanSpace.single j 1) (Du x))) 2
      (volume.restrict (interiorBox n r)) := by
    apply ((innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' hzr).ae_eq
    exact Eventually.of_forall fun x => (raw_inner v _ h Du x).symm
  have hb := size_le_mul hpr hq zero_le_one (show ∀ᵐ x ∂volume.restrict (interiorBox n r),
      ‖raw v h (fun y => inner ℝ (EuclideanSpace.single j 1) (Du y)) x‖ ≤ 1 * ‖principal η v h Du x‖ from by
    filter_upwards [ae_restrict_mem (interiorBox_open n r).measurableSet] with x hx
    rw [raw_inner, BoundaryEnergy.principal, hone x hx, one_smul, one_mul]
    simpa only [coordinate_norm_one, one_mul] using norm_inner_le_norm (𝕜 := ℝ)
      (EuclideanSpace.single j (1 : ℝ)) (raw v h Du x))
  rw [one_mul] at hb
  exact hb.trans (restrict_size_le hsub hp)

end HotSpots.InteriorEnergy

namespace HotSpots.InteriorPDE
open Rectangles WeakDifference L2Raw BoundaryEnergy InteriorEnergy
variable {n : ℕ} {r R : ℝ}

theorem Coefficients.all_partials (A : Coefficients n R) (hr : 0 < r) (hrR : r < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Solution A, ∀ a : Fin (n + 1),
      ∀ j : Fin (n + 1), ∃ g : Lp ℝ 2 (volume.restrict (interiorBox n r)),
        HasWeakPartial (interiorBox n r) (EuclideanSpace.single a 1)
          (fun x => inner ℝ (EuclideanSpace.single j 1) (z.Du x)) g ∧ ‖g‖ ≤ K * z.sourceSize := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  obtain ⟨η, hη, hηrange, hone⟩ := exists_energy_cutoff (n := n) hrs
  have hηb : ∀ x, |η x| ≤ 1 := fun x => by rw [abs_of_nonneg (hηrange x).1]; exact (hηrange x).2
  have hone' : ∀ x ∈ interiorBox n r, η x = 1 := by
    intro x hx
    apply hone x
    apply subset_closure
    rw [interiorBox_eq_wholeSpace_inter hr] at hx
    exact hx.2
  obtain ⟨B, hB, hBη⟩ := SmoothCutoff.gradient_bound η
  refine ⟨A.cutoffConstant B, A.cutoffConstant_nonneg hB, ?_⟩
  intro z a j
  let f := fun x => inner ℝ (EuclideanSpace.single j 1) (z.Du x)
  have hf : MemLp f 2 (volume.restrict (interiorBox n R)) :=
    (innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' z.weak.2.1
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR.le) (fun _ => hrR.le)
  have hbound : ∀ h : ℝ, 0 < h → h < R - s →
      ‖L2Translation.domainDifference (interiorBox n r) (interiorBox_open n R).measurableSet (hf.toLp f)
        (EuclideanSpace.single a 1) h‖ ≤ A.cutoffConstant B * z.sourceSize := by
    intro h hh hsmall
    have hhs : s + |h| < R := by rw [abs_of_pos hh]; linarith
    have hhr : r + |h| < R := by linarith
    have hhe := L2Translation.domainDifference_raw_ae (interiorBox_open n R).measurableSet hf
      (EuclideanSpace.single a 1) h hsub (interiorBox_shift hr hhr a)
    rw [← size_lp, size_congr hhe]
    have hsubS : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR.le) (fun _ => hsR.le)
    have hz := raw_memLp_on (EuclideanSpace.single a 1) h hsubS (interiorBox_shift hs hhs a) z.weak.2.1
    exact (principal_coordinate_size_le hrs.le η hone' _ h hz j).trans
      (z.cutoff_bound hs hhs hh.ne' η hη hηb hB hBη a)
  obtain ⟨g, hg, hgn⟩ := fullBox_difference_converse hr hrR.le (hf.toLp f) a (sub_pos.mpr hsR) hbound
  exact ⟨g, hg.congr (ae_restrict_of_ae_restrict_of_subset hsub hf.coeFn_toLp) EventuallyEq.rfl, hgn⟩

end HotSpots.InteriorPDE
