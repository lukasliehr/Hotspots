import HotSpots.Sobolev.Approximation.CompactInteriorApproximation
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! The same compact interior sequence converges in every equivalent bounded
positive weighted H1 graph. No convexity assumption is used. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Mollification
open WeightedSobolev
variable {d : ℕ} {D F : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem compact_interior_weighted_approximation
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hF : IsCompact F) (hFD : F ⊆ D) (hf : HasH1Gradient D f G)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → f x = 0) :
    HasH1Gradient univ (D.indicator f) (D.indicator G) ∧
    ∃ (u : ℕ → Space d → ℝ)
      (hu : ∀ n, HasH1Gradient D (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧ tsupport (u n) ⊆ D) ∧
      Tendsto (fun n => ∫ x, ‖u n x - D.indicator f x‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, ‖gradient (u n) x - D.indicator G x‖ ^ 2) atTop (𝓝 0) ∧
      (∀ W : Weight D, Tendsto (fun n => WeightedSobolev.ofHasH1Gradient W (hu n))
        atTop (𝓝 (WeightedSobolev.ofHasH1Gradient W hf))) ∧
      ((∀ᵐ x ∂volume.restrict D, 0 ≤ f x) → ∀ n x, 0 ≤ u n x) := by
  have hext := interior_zero_extension hD hb hF hFD hf hz
  obtain ⟨u, hug, hs, ht, hGt, hp⟩ := compact_interior_approximation hD hb hF hFD hf hz
  have hu n : HasH1Gradient D (u n) (gradient (u n)) := (hug n).restrict (subset_univ _)
  have htD : Tendsto (fun n => ∫ x in D, ‖u n x - f x‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (g := fun n =>
      ∫ x, ‖u n x - D.indicator f x‖ ^ 2) _ ht
    intro n
    have hm : Integrable (fun x => ‖u n x - D.indicator f x‖ ^ 2) volume := by
      simpa only [Measure.restrict_univ, Pi.sub_apply] using! ((hug n).1.sub hext.1).norm.integrable_sq
    have he : (∫ x in D, ‖u n x - f x‖ ^ 2) =
        ∫ x in D, ‖u n x - D.indicator f x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [indicator_of_mem hx]
    rw [he]
    exact setIntegral_le_integral hm (Eventually.of_forall fun _ => sq_nonneg _)
  have hGtD : Tendsto (fun n => ∫ x in D, ‖gradient (u n) x - G x‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (g := fun n =>
      ∫ x, ‖gradient (u n) x - D.indicator G x‖ ^ 2) _ hGt
    intro n
    have hm : Integrable (fun x => ‖gradient (u n) x - D.indicator G x‖ ^ 2) volume := by
      simpa only [Measure.restrict_univ, Pi.sub_apply] using! ((hug n).2.1.sub hext.2.1).norm.integrable_sq
    have he : (∫ x in D, ‖gradient (u n) x - G x‖ ^ 2) =
        ∫ x in D, ‖gradient (u n) x - D.indicator G x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [indicator_of_mem hx]
    rw [he]
    exact setIntegral_le_integral hm (Eventually.of_forall fun _ => sq_nonneg _)
  refine ⟨hext, u, hu, hs, ht, hGt, ?_, hp⟩
  intro W
  have hgraph := Sobolev.ofHasH1Gradient_tendsto hu hf htD hGtD
  simpa only [Function.comp_def, WeightedSobolev.graphEquiv_ofHasH1Gradient W hD] using
    ((WeightedSobolev.graphEquiv W).continuous.tendsto (Sobolev.ofHasH1Gradient hf)).comp hgraph

end HotSpots.Mollification
