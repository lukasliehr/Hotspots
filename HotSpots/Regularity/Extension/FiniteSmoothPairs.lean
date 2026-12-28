import HotSpots.Regularity.Extension.FiniteBufferedDensity

/-! Smooth representatives inside the actual finite weak-array space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeakArray
variable {d m : ℕ} {D O : Set (Space d)}

def smoothPairs (D : Set (Space d)) (m : ℕ) : Set (graph D m) :=
  {z | ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    scalarMap D m z =ᵐ[volume.restrict D] f}

theorem restrict_mem_closure_smoothPairs (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hD : MeasurableSet D) (hDO : D ⊆ O) {b : ℝ} (hb : 0 < b)
    (hbuffer : ∀ x ∈ D, Metric.closedBall x b ⊆ O) (u : graph O m) :
    restrict hDO u ∈ closure (smoothPairs D m) := by
  obtain ⟨_, z, f, hs, ht⟩ := WeakArrayMollification.exists_buffered_approximation hO hbO hD hb hbuffer u
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun j => ⟨f j, (hs j).1, (hs j).2.1, (hs j).2.2⟩

theorem exists_smooth_sequence {u : graph D m} (hu : u ∈ closure (smoothPairs D m)) :
    ∃ (z : ℕ → graph D m) (f : ℕ → Space d → ℝ),
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        scalarMap D m (z j) =ᵐ[volume.restrict D] f j) ∧ Tendsto z atTop (𝓝 u) := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose f hf hc he using hz
  exact ⟨z, f, fun j => ⟨hf j, hc j, he j⟩, ht⟩

end HotSpots.WeakArray
