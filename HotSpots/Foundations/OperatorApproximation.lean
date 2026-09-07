import Mathlib

/-! Norm limits of actual compact operators, with the normed-space interface kept abstract. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots

theorem compact_of_norm_approximation {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {l : Filter ι} [l.NeBot] (J : V →L[ℝ] H) (P : ι → V →L[ℝ] H)
    (hnorm : Tendsto (fun i => ‖P i - J‖) l (𝓝 0))
    (hP : ∀ᶠ i in l, IsCompactOperator (P i)) : IsCompactOperator J := by
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm) hP

end HotSpots
