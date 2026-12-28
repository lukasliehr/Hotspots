import HotSpots.Sobolev.Approximation.InteriorGlobalMollification

/-! A compact cutoff turns global mollification into approximation supported
strictly inside the original domain, preserving nonnegativity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

namespace HotSpots.Mollification
variable {d : ℕ} {D F : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem compact_interior_approximation (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hF : IsCompact F) (hFD : F ⊆ D) (hf : HasH1Gradient D f G)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → f x = 0) :
    ∃ (u : ℕ → Space d → ℝ)
      (hu : ∀ n, HasH1Gradient univ (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧ tsupport (u n) ⊆ D) ∧
      Tendsto (fun n => ∫ x, ‖u n x - D.indicator f x‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, ‖gradient (u n) x - D.indicator G x‖ ^ 2) atTop (𝓝 0) ∧
      ((∀ᵐ x ∂volume.restrict D, 0 ≤ f x) → ∀ n x, 0 ≤ u n x) := by
  have hext := interior_zero_extension hD hb hF hFD hf hz
  obtain ⟨v, hv, hvs, hfv, hGv, hpv⟩ := global_mollification hD hb hext
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, δ, hδ, hone⟩ :=
    exists_compact_cutoff hF hD hb hFD
  have hnear (x : Space d) (hx : x ∈ F) : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    exact hone y (mem_cthickening_of_dist_le y x δ F hx hy.le)
  have hχone (x : Space d) (hx : x ∈ F) : χ x = 1 := (hnear x hx).eq_of_nhds
  have hχgrad (x : Space d) (hx : x ∈ F) : gradient χ x = 0 := by
    have hd : fderiv ℝ χ x = 0 := by rw [(hnear x hx).fderiv_eq]; simp
    simp [gradient, hd]
  have hχm : AEStronglyMeasurable χ volume := hχ.continuous.aestronglyMeasurable
  have hχb : ∀ᵐ x ∂volume, ‖χ x‖ ≤ 1 := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  have hgrad := continuous_gradient (hχ.of_le (by simp))
  obtain ⟨M, hM⟩ := (compactSupport_gradient hcχ).exists_bound_of_continuousOn
    hgrad.continuousOn
  have hgb : ∀ᵐ x ∂volume, ‖gradient χ x‖ ≤ max M 0 := Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport (gradient χ)
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hf₂ : MemLp (D.indicator f) 2 volume := by
    simpa only [Measure.restrict_univ] using hext.1
  have hG₂ : MemLp (D.indicator G) 2 volume := by
    simpa only [Measure.restrict_univ] using hext.2.1
  have hv₂ n : MemLp (v n) 2 volume := by
    simpa only [Measure.restrict_univ] using (hv n).1
  have hvG n : MemLp (gradient (v n)) 2 volume := by
    simpa only [Measure.restrict_univ] using (hv n).2.1
  have hzG := hf.gradient_zero_off_support hD hF.isClosed hz
  have hzero : ∀ᵐ x ∂volume, x ∉ F →
      D.indicator f x = 0 ∧ D.indicator G x = 0 := by
    filter_upwards [(ae_restrict_iff' hD.measurableSet).mp hz,
      (ae_restrict_iff' hD.measurableSet).mp hzG] with x hxf hxG hx
    by_cases hxD : x ∈ D
    · simpa only [indicator_of_mem hxD] using ⟨hxf hxD hx, hxG hxD hx⟩
    · simp [hxD]
  have hscalar : (fun x => χ x • D.indicator f x) =ᵐ[volume] D.indicator f := by
    filter_upwards [hzero] with x hx
    by_cases hxF : x ∈ F
    · rw [hχone x hxF, one_smul]
    · rw [(hx hxF).1, smul_zero]
  have hvector : (fun x => χ x • D.indicator G x +
      D.indicator f x • gradient χ x) =ᵐ[volume] D.indicator G := by
    filter_upwards [hzero] with x hx
    by_cases hxF : x ∈ F
    · rw [hχone x hxF, hχgrad x hxF, one_smul, smul_zero, add_zero]
    · rw [(hx hxF).1, (hx hxF).2, smul_zero, zero_smul, add_zero]
  let u := fun n x => χ x * v n x
  have hus n : ContDiff ℝ ∞ (u n) := hχ.mul (hvs n).1
  have huc n : HasCompactSupport (u n) ∧ tsupport (u n) ⊆ D :=
    smooth_mul_compact_support hcχ hsχ
  have hu n : HasH1Gradient univ (u n) (gradient (u n)) :=
    hasH1Gradient_test (hus n) (huc n).1
  refine ⟨u, hu, fun n => ⟨hus n, (huc n).1, (huc n).2⟩, ?_, ?_, ?_⟩
  · apply (L2Composition.fixed_smul_error_tendsto hχm hχb hv₂ hf₂ hfv).congr'
    apply Eventually.of_forall
    intro n
    apply integral_congr_ae
    filter_upwards [hscalar] with x hx
    simp only [hx, smul_eq_mul]
    rfl
  · have h₁ := L2Composition.fixed_smul_error_tendsto hχm hχb hvG hG₂ hGv
    have h₂ := L2Composition.fixed_vector_error_tendsto hgrad.aestronglyMeasurable hgb hv₂ hf₂ hfv
    have hs := L2Composition.add_error_tendsto
      (fun n => L2Composition.bounded_smul_memLp hχm (hvG n) hχb)
      (fun n => L2VectorMultiplier.memLp (gradient χ) hgrad.aestronglyMeasurable hgb (hv₂ n))
      (L2Composition.bounded_smul_memLp hχm hG₂ hχb)
      (L2VectorMultiplier.memLp (gradient χ) hgrad.aestronglyMeasurable hgb hf₂) h₁ h₂
    apply hs.congr'
    apply Eventually.of_forall
    intro n
    apply integral_congr_ae
    filter_upwards [hvector] with x hx
    rw [hx]
    change ‖χ x • gradient (v n) x + v n x • gradient χ x - _‖ ^ 2 =
      ‖gradient (fun y => χ y * v n y) x - _‖ ^ 2
    rw [gradient_mul_at (hχ.differentiable (by simp) x)
      ((hvs n).1.differentiable (by simp) x)]
  · intro hp n x
    exact mul_nonneg (hχ01 x).1 (hpv hp n x)

end HotSpots.Mollification
