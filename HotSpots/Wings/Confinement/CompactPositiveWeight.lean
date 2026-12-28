import HotSpots.Core.SpectralGap.RealDensityWeight

/-! Actual bounded weights from positive densities continuous on a compact closure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (hK : MeasurableSet K)
  (hc : IsCompact (closure K)) (hn : K.Nonempty) (f : Space d → ℝ)
  (hf : ContinuousOn f (closure K)) (hp : ∀ z ∈ closure K, 0 < f z)

include hc hn hf hp in
theorem compact_positive_bounds : ∃ m M : ℝ, 0 < m ∧ ∀ z ∈ closure K, m ≤ f z ∧ f z ≤ M := by
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hn.closure hf
  obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hn.closure hf
  exact ⟨f a, f b, hp a ha, fun z hz => ⟨hmin hz, hmax hz⟩⟩

def compactPositiveWeight : Weight K :=
  continuousDensityWeight hK f (hf.mono subset_closure)
    (compact_positive_bounds hc hn f hf hp).choose_spec.choose_spec.1
    (fun z hz => ((compact_positive_bounds hc hn f hf hp).choose_spec.choose_spec.2 z (subset_closure hz)).1)
    (fun z hz => ((compact_positive_bounds hc hn f hf hp).choose_spec.choose_spec.2 z (subset_closure hz)).2)

theorem compactPositiveWeight_density :
    (fun z => ((compactPositiveWeight hK hc hn f hf hp).density z : ℝ)) =ᵐ[volume.restrict K] f :=
  continuousDensityWeight_density _ _ _ _ _ _

include hc hf in
theorem compact_positive_integrable : IntegrableOn f K :=
  (hf.integrableOn_compact hc).mono_set subset_closure

end HotSpots.WeightedSobolev
