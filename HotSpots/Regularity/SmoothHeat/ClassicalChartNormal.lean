import HotSpots.Regularity.SmoothHeat.ClassicalChartFlux
import HotSpots.Regularity.SmoothHeat.ClassicalWeightedDivergence
import HotSpots.Regularity.Elliptic.RegularSublevelChart

/-! The inverse-transposed coordinate normal is a true sublevel normal.
The relation is proved from the chart's level-set geometry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Rectangles
variable {n : ℕ} {R c : ℝ} {F : Space (n + 1) → ℝ}

theorem flat_mem_closure_halfBox (hR : 0 < R) {z : Space (n + 1)}
    (hz : z ∈ fullBox (n + 1) R) (hl : z (Fin.last n) = 0) :
    z ∈ closure (halfBox n R) := by
  let e : Space (n + 1) := EuclideanSpace.single (Fin.last n) 1
  have hcont : Continuous (fun t : ℝ => z + t • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => z + t • e) (𝓝[>] 0) (𝓝 z) := by
    simpa only [zero_smul, add_zero] using!
      (hcont.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  apply mem_closure_of_tendsto ht
  filter_upwards [ht.eventually ((box_open _ _).mem_nhds hz), self_mem_nhdsWithin] with t hbox hpos
  rw [halfBox_eq_halfSpace_inter hR]
  refine ⟨?_, hbox⟩
  change 0 < (z + t • e) (Fin.last n)
  simpa [e, hl] using hpos

theorem flat_level_value (hR : 0 < R) (hF : Continuous F)
    (hside : ∀ y ∈ fullBox (n + 1) R, F y < c ↔ 0 < y (Fin.last n))
    {z : Space (n + 1)} (hz : z ∈ fullBox (n + 1) R) (hl : z (Fin.last n) = 0) : F z = c := by
  have hsub : halfBox n R ⊆ {y | F y ≤ c} := by
    intro y hy
    rw [halfBox_eq_halfSpace_inter hR] at hy
    exact ((hside y hy.2).mpr hy.1).le
  have hle : F z ≤ c :=
    (closure_minimal hsub (isClosed_le hF continuous_const)) (flat_mem_closure_halfBox hR hz hl)
  have hge : c ≤ F z := by
    apply le_of_not_gt
    intro hh
    have hp := (hside z hz).mp hh
    simpa only [hl, lt_self_iff_false] using hp
  exact le_antisymm hle hge

theorem flat_directional_zero (hR : 0 < R) (hF : ContDiff ℝ 1 F)
    (hflat : ∀ y ∈ fullBox (n + 1) R, y (Fin.last n) = 0 → F y = F 0)
    (v : Space (n + 1)) (hv : v (Fin.last n) = 0) : fderiv ℝ F 0 v = 0 := by
  have h0 : (0 : Space (n + 1)) ∈ fullBox (n + 1) R := fun _ => ⟨neg_neg_of_pos hR, hR⟩
  have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : Space (n + 1))) := by
    simpa only [zero_smul] using! hcont.tendsto (0 : ℝ)
  have he : (fun t : ℝ => F (t • v)) =ᶠ[𝓝 0] (fun _ => F 0) := by
    filter_upwards [ht.eventually ((box_open _ _).mem_nhds h0)] with t ht
    exact hflat _ ht (by simp [hv])
  have hd : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 := by
    have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const v
    have hF0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) := by
      simpa only [zero_smul] using! (hF.differentiable (by norm_num) 0).hasFDerivAt
    simpa only [Function.comp_def] using! hF0.comp_hasDerivAt 0 hline
  have h := he.deriv_eq
  rw [hd.deriv, deriv_const] at h
  exact h

theorem flat_gradient_normal (hR : 0 < R) (hF : ContDiff ℝ 1 F)
    (hflat : ∀ y ∈ fullBox (n + 1) R, y (Fin.last n) = 0 → F y = F 0) :
    gradient F 0 = gradient F 0 (Fin.last n) • EuclideanSpace.single (Fin.last n) 1 := by
  apply PiLp.ext
  intro i
  by_cases hi : i = Fin.last n
  · subst i
    simp
  · have hz := flat_directional_zero hR hF hflat (EuclideanSpace.single i 1) (by simp [hi, Ne.symm hi])
    rw [gradient_coordinate]
    change fderiv ℝ F 0 (EuclideanSpace.single i 1) = _
    rw [hz]
    simp [hi, Ne.symm hi]

end HotSpots.Rectangles

namespace HotSpots.SmoothVolumeChart
open Rectangles
variable {n : ℕ} {q : Space (n + 1) → ℝ}

theorem gradient_normal_form (T : SmoothVolumeChart (n + 1)) (hq : ContDiff ℝ 1 q)
    {R : ℝ} (hR : 0 < R)
    (hside : ∀ y ∈ fullBox (n + 1) R, q (T.homeomorph y) < q (T.homeomorph 0) ↔
      0 < y (Fin.last n)) :
    ∃ a : ℝ, gradient q (T.homeomorph 0) =
      a • (T.inverseJacobian 0).adjoint (EuclideanSpace.single (Fin.last n) 1) := by
  let F := q ∘ T.homeomorph
  have hF : ContDiff ℝ 1 F := hq.comp (T.smooth.of_le (by simp))
  have hg := flat_gradient_normal hR hF (fun y hy hl => flat_level_value hR hF.continuous hside hy hl)
  have he := VolumePullback.gradient_comp (T.smooth.differentiable (by simp))
    (hq.differentiable (by norm_num)) 0
  refine ⟨gradient F 0 (Fin.last n), ?_⟩
  calc
    _ = (T.inverseJacobian 0).adjoint (gradient F 0) := by
      rw [he]
      exact (T.inverseJacobian_adjoint_jacobian_adjoint 0 _).symm
    _ = _ := by simpa only [map_smul] using! congrArg (T.inverseJacobian 0).adjoint hg

end HotSpots.SmoothVolumeChart
