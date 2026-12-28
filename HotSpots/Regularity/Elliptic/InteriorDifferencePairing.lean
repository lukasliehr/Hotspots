import HotSpots.Regularity.Elliptic.VectorDifferencePairing
import HotSpots.Regularity.BoundaryH2.InteriorGeometry

/-! Strong quotient limits in every direction on a smaller interior box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Rectangles
open WeakDifference L2Raw BoundaryEnergy
variable {n : ℕ} {r R : ℝ}

theorem fullBox_raw_pairing_tendsto (hr : 0 < r) (hrR : r < R)
    {f φ : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (interiorBox n R) f G)
    (hφ : MemLp φ 2 (volume.restrict (interiorBox n r))) (a : Fin (n + 1)) :
    Tendsto (fun h : ℝ => ∫ x in interiorBox n r, WeakDifference.raw (EuclideanSpace.single a 1) h f x * φ x)
      (𝓝[≠] 0) (𝓝 (∫ x in interiorBox n r, inner ℝ (G x) (EuclideanSpace.single a 1) * φ x)) := by
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR.le) (fun _ => hrR.le)
  obtain ⟨g, hg, ht⟩ := fullBox_difference_tendsto hr hrR (hf.1.toLp f) (hf.2.1.toLp G)
    (hf.congr hf.1.coeFn_toLp.symm hf.2.1.coeFn_toLp.symm) a
  have hga : g =ᵐ[volume.restrict (interiorBox n r)] (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) := by
    filter_upwards [hg, ae_restrict_of_ae_restrict_of_subset hsub hf.2.1.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hl : inner ℝ g (hφ.toLp φ) = ∫ x in interiorBox n r, inner ℝ (G x) (EuclideanSpace.single a 1) * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hga, hφ.coeFn_toLp] with x hx hy
    simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hp := Tendsto.inner (𝕜 := ℝ) ht (tendsto_const_nhds (x := hφ.toLp φ))
  rw [hl] at hp
  apply hp.congr' ?_
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [habs.eventually (gt_mem_nhds (sub_pos.mpr hrR))] with h hh
  have he := L2Translation.domainDifference_raw_ae (interiorBox_open n R).measurableSet hf.1
    (EuclideanSpace.single a 1) h hsub (interiorBox_shift hr (by linarith) a)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he, hφ.coeFn_toLp] with x hx hy
  simpa only [hy, RCLike.inner_apply, conj_trivial, mul_comm] using!
    congrArg (fun t : ℝ => φ x * t) hx


theorem fullBox_vector_pairing_tendsto (hr : 0 < r) (hrR : r < R)
    {F ψ Z : Space (n + 1) → Space (n + 1)} {DF : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hF : MemLp F 2 (volume.restrict (interiorBox n R)))
    (hDF : ∀ i, HasH1Gradient (interiorBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (F x)) (DF i))
    (hψ : MemLp ψ 2 (volume.restrict (interiorBox n r))) (hZ : MemLp Z 2 (volume.restrict (interiorBox n r)))
    (a : Fin (n + 1))
    (hZa : ∀ i, (fun x => inner ℝ (EuclideanSpace.single i 1) (Z x)) =ᵐ[volume.restrict (interiorBox n r)]
      (fun x => inner ℝ (DF i x) (EuclideanSpace.single a 1))) :
    Tendsto (fun h : ℝ => ∫ x in interiorBox n r, inner ℝ (raw (EuclideanSpace.single a 1) h F x) (ψ x))
      (𝓝[≠] 0) (𝓝 (∫ x in interiorBox n r, inner ℝ (Z x) (ψ x))) := by
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR.le) (fun _ => hrR.le)
  have hp (i : Fin (n + 1)) : MemLp (fun x => inner ℝ (EuclideanSpace.single i 1) (ψ x)) 2
      (volume.restrict (interiorBox n r)) := (innerSL ℝ (EuclideanSpace.single i 1)).comp_memLp' hψ
  have ht := tendsto_finsetSum Finset.univ (fun i _ => fullBox_raw_pairing_tendsto hr hrR (hDF i) (hp i) a)
  have hl : (∑ i, ∫ x in interiorBox n r, inner ℝ (DF i x) (EuclideanSpace.single a 1) *
      inner ℝ (EuclideanSpace.single i 1) (ψ x)) = ∫ x in interiorBox n r, inner ℝ (Z x) (ψ x) := by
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
  have hm := raw_memLp_on (EuclideanSpace.single a 1) h hsub (interiorBox_shift hr (by linarith) a) hF
  rw [integral_inner_eq_sum_coordinates hm hψ]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg
    (fun t => t * inner ℝ (EuclideanSpace.single i 1) (ψ x))
    (raw_inner (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) h F x)


end HotSpots.Rectangles
