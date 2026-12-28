import HotSpots.Core.SpectralGap.WeightedSubsetRepresentatives

/-! Integrals converge under eventual compact containment of inner domains;
the domains need not be nested. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.InnerDomain
open WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)

theorem integral_inner_domains {A : ℕ → Set (Space d)} (ho : IsOpen D)
    (V : ∀ j, Weight (A j)) (hA : ∀ j, MeasurableSet (A j))
    (hμ : ∀ j, (V j).measure = W.measure.restrict (A j))
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
    {g : Space d → ℝ} (hg : Integrable g W.measure) :
    Tendsto (fun j => ∫ x, g x ∂(V j).measure) atTop (𝓝 (∫ x, g x ∂W.measure)) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := W.measure)
    (F := fun j => (A j).indicator g) (f := g) (fun x => ‖g x‖)
    (fun j => hg.aestronglyMeasurable.indicator (hA j)) hg.norm
    (fun j => Eventually.of_forall fun x => by
      by_cases hx : x ∈ A j <;> simp [hx]) (by
      filter_upwards [W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx
      have hm : ∀ᶠ j in atTop, x ∈ A j :=
        (hinner {x} isCompact_singleton (singleton_subset_iff.mpr hx)).mono fun j hj => hj (mem_singleton x)
      exact tendsto_const_nhds.congr' (hm.mono fun j hj => (indicator_of_mem hj g).symm))
  have he (j : ℕ) : (∫ x, (A j).indicator g x ∂W.measure) = ∫ x, g x ∂(V j).measure := by
    rw [integral_indicator (hA j)]
    exact congrArg (fun m : Measure (Space d) => ∫ x, g x ∂m) (hμ j).symm
  simpa only [he] using ht

end HotSpots.InnerDomain
