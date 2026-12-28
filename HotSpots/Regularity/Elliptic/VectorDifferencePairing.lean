import HotSpots.Regularity.Elliptic.LocalDifferencePairing
import HotSpots.Regularity.BoundaryH2.BoundaryTangentialPartials

/-! Vector difference limits against arbitrary L2 tests, obtained from the
actual coordinate weak gradients and finite orthonormal expansion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Raw
variable {d : ℕ}

theorem inner_eq_sum_coordinates (u v : Space d) :
    inner ℝ u v = ∑ i, inner ℝ (EuclideanSpace.single i 1) u * inner ℝ (EuclideanSpace.single i 1) v := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _ = inner ℝ u (∑ i, inner ℝ (e i) v • e i) := by rw [e.sum_repr']
    _ = _ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [real_inner_smul_right, e, EuclideanSpace.basisFun_apply]
      rw [real_inner_comm u (EuclideanSpace.single i 1), mul_comm]

theorem integral_inner_eq_sum_coordinates {μ : Measure (Space d)} {u v : Space d → Space d}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, inner ℝ (u x) (v x) ∂μ) =
      ∑ i, ∫ x, inner ℝ (EuclideanSpace.single i 1) (u x) * inner ℝ (EuclideanSpace.single i 1) (v x) ∂μ := by
  calc
    _ = ∫ x, ∑ i, inner ℝ (EuclideanSpace.single i 1) (u x) *
        inner ℝ (EuclideanSpace.single i 1) (v x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => inner_eq_sum_coordinates (u x) (v x))
    _ = _ := integral_finsetSum Finset.univ (fun i _ =>
      ((innerSL ℝ (EuclideanSpace.single i 1)).comp_memLp' hu).integrable_mul
        ((innerSL ℝ (EuclideanSpace.single i 1)).comp_memLp' hv))

end HotSpots.L2Raw

namespace HotSpots.Rectangles
open WeakDifference L2Raw BoundaryEnergy
variable {n : ℕ} {r R : ℝ}

theorem halfBox_vector_pairing_tendsto (hr : 0 < r) (hrR : r < R)
    {F ψ Z : Space (n + 1) → Space (n + 1)} {DF : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hF : MemLp F 2 (volume.restrict (halfBox n R)))
    (hDF : ∀ i, HasH1Gradient (halfBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (F x)) (DF i))
    (hψ : MemLp ψ 2 (volume.restrict (halfBox n r))) (hZ : MemLp Z 2 (volume.restrict (halfBox n r)))
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    (hZa : ∀ i, (fun x => inner ℝ (EuclideanSpace.single i 1) (Z x)) =ᵐ[volume.restrict (halfBox n r)]
      (fun x => inner ℝ (DF i x) (EuclideanSpace.single a 1))) :
    Tendsto (fun h : ℝ => ∫ x in halfBox n r, inner ℝ (raw (EuclideanSpace.single a 1) h F x) (ψ x))
      (𝓝[≠] 0) (𝓝 (∫ x in halfBox n r, inner ℝ (Z x) (ψ x))) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have hp (i : Fin (n + 1)) : MemLp (fun x => inner ℝ (EuclideanSpace.single i 1) (ψ x)) 2
      (volume.restrict (halfBox n r)) := (innerSL ℝ (EuclideanSpace.single i 1)).comp_memLp' hψ
  have ht := tendsto_finsetSum Finset.univ (fun i _ => halfBox_raw_pairing_tendsto hr hrR (hDF i) (hp i) a ha)
  have hl : (∑ i, ∫ x in halfBox n r, inner ℝ (DF i x) (EuclideanSpace.single a 1) *
      inner ℝ (EuclideanSpace.single i 1) (ψ x)) = ∫ x in halfBox n r, inner ℝ (Z x) (ψ x) := by
    rw [integral_inner_eq_sum_coordinates hZ hψ]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [hZa i] with x hx
    rw [hx]
  rw [hl] at ht
  apply ht.congr' ?_
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [habs.eventually (gt_mem_nhds (sub_pos.mpr hrR))] with h hh
  have hm := raw_memLp_on (EuclideanSpace.single a 1) h hsub (halfBox_shift hr (by linarith) a ha) hF
  rw [integral_inner_eq_sum_coordinates hm hψ]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg
    (fun t => t * inner ℝ (EuclideanSpace.single i 1) (ψ x))
    (raw_inner (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) h F x)

end HotSpots.Rectangles
