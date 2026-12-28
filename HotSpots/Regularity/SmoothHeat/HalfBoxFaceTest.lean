import HotSpots.Regularity.SmoothHeat.ClassicalHalfBoxGreen

/-! Every transverse compact smooth test is the actual boundary value of
a full-chart-box test. No zero trace is imposed at the physical face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.Rectangles
variable {n : ℕ} {R : ℝ}

theorem exists_physicalFace_test (hR : 0 < R) (φ : Sobolev.Test (fullBox n R)) :
    ∃ ψ : Sobolev.Test (fullBox (n + 1) R), ∀ y, ψ (physicalFace n y) = φ y := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let H : Space (n + 1) → ℝ := fun z =>
    φ (Cylinder.coordinate n z).2 * χ (Cylinder.coordinate n z).1
  have hH : ContDiff ℝ ∞ H :=
    (φ.smooth.comp (Cylinder.coordinate n).contDiff.snd).mul
      (χ.contDiff.comp (Cylinder.coordinate n).contDiff.fst)
  have hs : tsupport H ⊆ (Cylinder.coordinate n) ⁻¹' (tsupport χ ×ˢ tsupport φ) := by
    intro z hz
    exact ⟨tsupport_comp_subset_preimage χ (Cylinder.coordinate n).continuous.fst
        (tsupport_mul_subset_right hz),
      tsupport_comp_subset_preimage φ (Cylinder.coordinate n).continuous.snd
        (tsupport_mul_subset_left hz)⟩
  have hcH : HasCompactSupport H :=
    ((Cylinder.coordinate n).toHomeomorph.isCompact_preimage.mpr
      (χ.hasCompactSupport.prod φ.compact)).of_isClosed_subset (isClosed_tsupport H) hs
  have hbox : tsupport H ⊆ fullBox (n + 1) R := by
    intro z hz
    have hh := hs hz
    have ht : |z 0| ≤ R / 2 := by
      simpa only [χ.tsupport_eq, mem_closedBall, Real.dist_eq, sub_zero,
        Cylinder.coordinate_head, χ] using hh.1
    have hy := φ.supported hh.2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    · exact hy j
  let S := coordinateSwap (Fin.last n)
  have hSinv : S.symm = S := by
    simp only [S, coordinateSwap, permute, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.symm_swap]
  let ψ : Space (n + 1) → ℝ := H ∘ S.symm
  have hcψ : HasCompactSupport ψ := hcH.comp_homeomorph S.symm.toHomeomorph
  have hsψ : tsupport ψ ⊆ fullBox (n + 1) R := by
    intro z hz
    have hzS := hbox (tsupport_comp_subset_preimage H S.symm.continuous hz)
    rw [hSinv] at hzS
    intro i
    have hi := hzS (Equiv.swap (0 : Fin (n + 1)) (Fin.last n) i)
    simpa only [S, coordinateSwap, permute_apply,
      Equiv.symm_swap, Equiv.swap_apply_self] using hi
  refine ⟨⟨ψ, hH.comp S.symm.toContinuousLinearEquiv.contDiff, hcψ, hsψ⟩, ?_⟩
  intro y
  have hχ : χ 0 = 1 := χ.one_of_mem_closedBall (by
    simp only [mem_closedBall, dist_self]
    exact χ.rIn_pos.le)
  change H (S.symm (S (Cylinder.point n (0, y)))) = φ y
  rw [S.symm_apply_apply]
  simp only [H, Cylinder.coordinate_point, hχ, mul_one]

end HotSpots.Rectangles
