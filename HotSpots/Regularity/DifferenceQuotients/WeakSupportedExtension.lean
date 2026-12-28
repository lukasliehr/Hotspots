import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Zero extension across artificial chart edges is an actual weak H1 pair
when its support stays in the chart. The compact support may touch the
physical boundary of the larger domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D U Ω K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem extend_supported (hf : HasH1Gradient U f G) (hU : IsOpen U) (hUD : U ⊆ D)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω) (hcover : D ∩ Ω ⊆ U)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hz : ∀ᵐ x ∂volume.restrict U, x ∉ K → f x = 0 ∧ G x = 0) :
    HasH1Gradient D (U.indicator f) (U.indicator G) := by
  have hfm : MemLp (U.indicator f) 2 (volume.restrict D) := by
    apply (memLp_indicator_iff_restrict hU.measurableSet).mpr
    simpa only [Measure.restrict_restrict_of_subset hUD] using hf.1
  have hGm : MemLp (U.indicator G) 2 (volume.restrict D) := by
    apply (memLp_indicator_iff_restrict hU.measurableSet).mpr
    simpa only [Measure.restrict_restrict_of_subset hUD] using hf.2.1
  obtain ⟨χ, hχ, hcχ, hsχ, _, δ, hδ, hone⟩ := Mollification.exists_compact_cutoff hK hΩ hbΩ hKΩ
  have hnear (x : Space d) (hx : x ∈ K) : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    exact hone y (mem_cthickening_of_dist_le y x δ K hx (le_of_lt hy))
  have hχone (x : Space d) (hx : x ∈ K) : χ x = 1 := (hnear x hx).eq_of_nhds
  have hχder (x : Space d) (hx : x ∈ K) : fderiv ℝ χ x = 0 := by
    rw [(hnear x hx).fderiv_eq]
    simp
  refine ⟨hfm, hGm, ?_⟩
  intro ψ hψ hcψ hsψ v
  let φ : Sobolev.Test U := ⟨χ * ψ, hχ.mul hψ, hcψ.mul_left,
    fun x hx => hcover ⟨hsψ (tsupport_mul_subset_right hx), hsχ (tsupport_mul_subset_left hx)⟩⟩
  have hφder (x : Space d) (hx : x ∈ K) : fderiv ℝ φ x v = fderiv ℝ ψ x v := by
    change fderiv ℝ (χ * ψ) x v = _
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x), hχder x hx]
    simp [hχone x hx]
  have htest : (∫ x in U, f x * fderiv ℝ ψ x v) = -(∫ x in U, inner ℝ (G x) v * ψ x) := by
    convert hf.2.2 φ φ.smooth φ.compact φ.supported v using 1
    · apply integral_congr_ae
      filter_upwards [hz] with x hx
      by_cases hmem : x ∈ K
      · rw [hφder x hmem]
      · rw [(hx hmem).1]
        simp
    · congr 1
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      by_cases hmem : x ∈ K
      · change inner ℝ (G x) v * ψ x = inner ℝ (G x) v * (χ x * ψ x)
        rw [hχone x hmem, one_mul]
      · rw [(hx hmem).2]
        simp
  have hl : (∫ x in D, U.indicator f x * fderiv ℝ ψ x v) = ∫ x in U, f x * fderiv ℝ ψ x v := by
    calc
      _ = ∫ x in D, U.indicator (fun y => f y * fderiv ℝ ψ y v) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ U <;> simp [hx]
      _ = _ := by rw [integral_indicator hU.measurableSet, Measure.restrict_restrict_of_subset hUD]
  have hr : (∫ x in D, inner ℝ (U.indicator G x) v * ψ x) = ∫ x in U, inner ℝ (G x) v * ψ x := by
    calc
      _ = ∫ x in D, U.indicator (fun y => inner ℝ (G y) v * ψ y) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ U <;> simp [hx]
      _ = _ := by rw [integral_indicator hU.measurableSet, Measure.restrict_restrict_of_subset hUD]
  rw [hl, hr]
  exact htest

end HotSpots.HasH1Gradient
