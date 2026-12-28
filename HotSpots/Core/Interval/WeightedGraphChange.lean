import HotSpots.Sobolev.WeakGradient.WeightedSobolev
import HotSpots.Core.Interval.WeightComparison

/-! The canonical bijection between two weighted weak graphs on the same
domain, and the relative scalar-norm and energy bounds. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

def changeWeight (w v : Weight K) : graph w ≃L[ℝ] graph v :=
  (graphEquiv w).symm.trans (graphEquiv v)

theorem scalar_graphEquiv (w : Weight K) (u : Sobolev.graph K) :
    scalarMap w (graphEquiv w u) = w.fromBase ℝ (Sobolev.scalarMap K u) := rfl

theorem gradient_graphEquiv (w : Weight K) (u : Sobolev.graph K) :
    gradientMap w (graphEquiv w u) = w.fromBase (Space d) (Sobolev.gradientMap K u) := rfl

theorem energy_graphEquiv (w : Weight K) (u : Sobolev.graph K) :
    energy w (graphEquiv w u) (graphEquiv w u) =
      ‖w.fromBase (Space d) (Sobolev.gradientMap K u)‖ ^ 2 := by
  change inner ℝ (w.fromBase (Space d) (Sobolev.gradientMap K u))
    (w.fromBase (Space d) (Sobolev.gradientMap K u)) = _
  exact real_inner_self_eq_norm_sq (x := w.fromBase (Space d) (Sobolev.gradientMap K u))

theorem changeWeight_toBase (w v : Weight K) (u : graph w) :
    toBaseGraph v (changeWeight w v u) = toBaseGraph w u :=
  (graphEquiv v).symm_apply_apply _

theorem changeWeight_scalar_upper (w v : Weight K) (M : ℝ)
    (h : ∀ᵐ x ∂volume.restrict K, (v.density x : ℝ) ≤ M * (w.density x : ℝ)) (u : graph w) :
    ‖scalarMap v (changeWeight w v u)‖ ^ 2 ≤ M * ‖scalarMap w u‖ ^ 2 := by
  have hb := w.norm_fromBase_compare_upper v M h
    (Sobolev.scalarMap K ((graphEquiv w).symm u))
  rw [← scalar_graphEquiv, ← scalar_graphEquiv, (graphEquiv w).apply_symm_apply] at hb
  exact hb

theorem changeWeight_scalar_lower (w v : Weight K) (m : ℝ)
    (h : ∀ᵐ x ∂volume.restrict K, m * (w.density x : ℝ) ≤ (v.density x : ℝ)) (u : graph w) :
    m * ‖scalarMap w u‖ ^ 2 ≤ ‖scalarMap v (changeWeight w v u)‖ ^ 2 := by
  have hb := w.norm_fromBase_compare_lower v m h
    (Sobolev.scalarMap K ((graphEquiv w).symm u))
  rw [← scalar_graphEquiv, ← scalar_graphEquiv, (graphEquiv w).apply_symm_apply] at hb
  exact hb

theorem changeWeight_energy_upper (w v : Weight K) (M : ℝ)
    (h : ∀ᵐ x ∂volume.restrict K, (v.density x : ℝ) ≤ M * (w.density x : ℝ)) (u : graph w) :
    energy v (changeWeight w v u) (changeWeight w v u) ≤ M * energy w u u := by
  have hb := w.norm_fromBase_compare_upper v M h
    (Sobolev.gradientMap K ((graphEquiv w).symm u))
  rw [← energy_graphEquiv, ← energy_graphEquiv, (graphEquiv w).apply_symm_apply] at hb
  exact hb

theorem changeWeight_energy_lower (w v : Weight K) (m : ℝ)
    (h : ∀ᵐ x ∂volume.restrict K, m * (w.density x : ℝ) ≤ (v.density x : ℝ)) (u : graph w) :
    m * energy w u u ≤ energy v (changeWeight w v u) (changeWeight w v u) := by
  have hb := w.norm_fromBase_compare_lower v m h
    (Sobolev.gradientMap K ((graphEquiv w).symm u))
  rw [← energy_graphEquiv, ← energy_graphEquiv, (graphEquiv w).apply_symm_apply] at hb
  exact hb

end HotSpots.WeightedSobolev
