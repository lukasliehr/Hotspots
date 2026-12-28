import HotSpots.Heat.Gradient.FiniteHeatRealization

/-! Sharp closure Lipschitz bounds from finite realizations on positive strips. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.ClassicalPDE
open WeightedSobolev
variable {d : ℕ} {q U : Space d → ℝ} {c : ℝ}

/-- The datum bound and Lipschitz constant are retained exactly. -/
theorem finite_realization_lipschitz
    (W : Weight {x | q x < c}) (hd : 0 < d)
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hU : ContDiff ℝ ∞ U) (hUc : ConvexOn ℝ univ U)
    (f : ScalarL2 W) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ M)
    (hreal : FiniteHeatRealization W hd (isOpen_lt hq.continuous continuous_const) hb
      (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn q c U f)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ F : Space d → ℝ,
      LipschitzOnWith ⟨M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ F (closure {x | q x < c}) ∧
      (∀ x ∈ closure {x | q x < c}, ‖F x‖ ≤ M) ∧
      neumannHeat W hd (isOpen_lt hq.continuous continuous_const) hb
        (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn t f =ᵐ[W.measure] F := by
  have ho : IsOpen {x | q x < c} := isOpen_lt hq.continuous continuous_const
  have hc : Convex ℝ {x | q x < c} := by
    simpa only [mem_univ, true_and] using hqc.convex_lt c
  obtain ⟨a, ha⟩ := hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hqc ha
  obtain ⟨J, F, hJ, hJpos, hIJ, hF⟩ := hreal ((t : ℝ) / 2) t (by positivity) (by exact half_lt_self ht)
  have htJ : (t : ℝ) ∈ J := hIJ ⟨by linarith, le_rfl⟩
  have hcont := hF.continuous_slice hcl htJ
  have hrep := hF.represents t htJ
  have hdiff (x : Space d) (hx : x ∈ closure {x | q x < c}) :
      DifferentiableAt ℝ (spatialSlice F t) x :=
    (spatialSlice_contDiffAt (hF.regular t htJ x (by rwa [hcl] at hx))).differentiableAt (by norm_num)
  have hgrad (x : Space d) (hx : x ∈ closure {x | q x < c}) :
      ‖gradient (spatialSlice F t) x‖ ≤ M / Real.sqrt (2 * (t : ℝ)) := by
    apply bernstein_of_local_extensions hq hqc hb ⟨a, ha⟩ hg isOpen_univ hU.contDiffOn hUc
      (subset_univ _) ht (by rwa [hcl] at hx) (hdiff x hx)
    intro s hs hst
    obtain ⟨K, G, hK, hKpos, hIK, hG⟩ := hreal s t hs hst
    have htK : (t : ℝ) ∈ K := hIK ⟨hst.le, le_rfl⟩
    refine ⟨K, G, hK, hIK, hG.with_bound hcl hKpos hf, ?_⟩
    exact Sobolev.lipschitz_representative_unique ho (hG.continuous_slice hcl htK) hcont
      (W.ae_iff.mp (hG.represents t htK)) (W.ae_iff.mp hrep)
  refine ⟨spatialSlice F t, ?_, ?_, hrep⟩
  · apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le hdiff _ hc.closure
    intro x hx
    have he : ‖gradient (spatialSlice F t) x‖ = ‖fderiv ℝ (spatialSlice F t) x‖ :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map _
    exact_mod_cast he ▸ hgrad x hx
  · intro x hx
    exact (hF.with_bound hcl hJpos hf).bound t htJ x (by rwa [hcl] at hx)

end HotSpots.ClassicalPDE
