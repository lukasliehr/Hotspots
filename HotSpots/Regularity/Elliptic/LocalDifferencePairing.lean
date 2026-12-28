import HotSpots.Regularity.BoundaryH2.LocalRawDifferenceBounds
import HotSpots.Regularity.BoundaryH2.L2RawPairingLimits

/-! Strong local difference convergence passes to every actual L2 pairing,
including pairings with H1 tests which meet the physical flat face. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Rectangles
variable {n : ℕ} {r R : ℝ}

theorem halfBox_raw_pairing_tendsto (hr : 0 < r) (hrR : r < R)
    {f φ : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (halfBox n R) f G)
    (hφ : MemLp φ 2 (volume.restrict (halfBox n r))) (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    Tendsto (fun h : ℝ => ∫ x in halfBox n r, WeakDifference.raw (EuclideanSpace.single a 1) h f x * φ x)
      (𝓝[≠] 0) (𝓝 (∫ x in halfBox n r, inner ℝ (G x) (EuclideanSpace.single a 1) * φ x)) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  obtain ⟨g, hg, ht⟩ := halfBox_difference_tendsto hr hrR (hf.1.toLp f) (hf.2.1.toLp G)
    (hf.congr hf.1.coeFn_toLp.symm hf.2.1.coeFn_toLp.symm) a ha
  have hga : g =ᵐ[volume.restrict (halfBox n r)] (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) := by
    filter_upwards [hg, ae_restrict_of_ae_restrict_of_subset hsub hf.2.1.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hl : inner ℝ g (hφ.toLp φ) = ∫ x in halfBox n r, inner ℝ (G x) (EuclideanSpace.single a 1) * φ x := by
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
  have he := L2Translation.domainDifference_raw_ae (halfBox_open n R).measurableSet hf.1
    (EuclideanSpace.single a 1) h hsub (halfBox_shift hr (by linarith) a ha)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he, hφ.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

end HotSpots.Rectangles
