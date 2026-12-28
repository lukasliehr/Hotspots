import HotSpots.Sobolev.WeakGradient.WeightedSobolev
import HotSpots.Spectrum.Forms.NeumannResolvent
import HotSpots.Spectrum.Forms.VariationalResolvent

/-! Instantiation of the variational resolvent on the constructed weighted graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem scalarMap_graphEquiv (w : Weight K) (u : Sobolev.graph K) :
    scalarMap w (graphEquiv w u) = w.fromBase ℝ (Sobolev.scalarMap K u) := rfl

theorem scalarMap_denseRange (w : Weight K) (hK : IsOpen K) : DenseRange (scalarMap w) := by
  have h : DenseRange (fun u : Sobolev.graph K =>
      w.lpEquiv ℝ (Sobolev.scalarMap K u)) :=
    (w.lpEquiv ℝ).surjective.denseRange.comp (Sobolev.scalarMap_denseRange hK)
      (w.lpEquiv ℝ).continuous
  apply h.mono
  rintro y ⟨u, rfl⟩
  exact ⟨graphEquiv w u, rfl⟩

theorem variational_energy (w : Weight K) (u v : graph w) :
    Variational.energy (scalarMap w) u v = energy w u v := by
  rw [Variational.energy, graph_inner, add_sub_cancel_left]

def resolvent (w : Weight K) : ScalarL2 w →L[ℝ] ScalarL2 w :=
  Variational.resolvent (scalarMap w)

theorem resolvent_selfAdjoint (w : Weight K) : IsSelfAdjoint (resolvent w) :=
  Variational.resolvent_selfAdjoint (scalarMap w)

theorem resolvent_nonneg (w : Weight K) (f : ScalarL2 w) :
    0 ≤ inner ℝ (resolvent w f) f := Variational.resolvent_nonneg (scalarMap w) f

theorem resolvent_norm_le_one (w : Weight K) : ‖resolvent w‖ ≤ 1 :=
  Variational.resolvent_norm_le_one (scalarMap w) (scalarMap_norm_le_one w)

theorem resolvent_injective (w : Weight K) (hK : IsOpen K) : Function.Injective (resolvent w) :=
  Variational.resolvent_injective (scalarMap w) (scalarMap_denseRange w hK)

theorem resolvent_compact_of_inclusion (w : Weight K) (h : IsCompactOperator (scalarMap w)) :
    IsCompactOperator (resolvent w) := Variational.resolvent_compact (scalarMap w) h

end HotSpots.WeightedSobolev
