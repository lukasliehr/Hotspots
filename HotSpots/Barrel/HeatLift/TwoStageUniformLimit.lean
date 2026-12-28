import HotSpots.Definitions

/-! A diagonal-free `p`-then-regularization limit.  The regularization
index is fixed before the main index tends to infinity. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace HotSpots

/-- If a nonnegative error is bounded, for every fixed regularization
index, by twice an error that vanishes with the regularization plus a
remainder that vanishes in the main index, then the original error tends
to zero.  This keeps the two limits in their required order. -/
theorem tendsto_zero_of_two_stage
    (error shift : ℕ → ℝ) (remainder : ℕ → ℕ → ℝ)
    (herror : ∀ n, 0 ≤ error n)
    (hshift : Tendsto shift atTop (𝓝 0))
    (hremainder : ∀ m, Tendsto (remainder m) atTop (𝓝 0))
    (hbound : ∀ m n, error n ≤ 2 * shift m + remainder m n) :
    Tendsto error atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (herror n)
  · intro b hb
    have hb4 : 0 < b / 4 := by linarith
    obtain ⟨m, hm⟩ := (hshift.eventually (eventually_lt_nhds hb4)).exists
    have hb2 : 0 < b / 2 := by linarith
    filter_upwards [(hremainder m).eventually (eventually_lt_nhds hb2)] with n hn
    exact (hbound m n).trans_lt (by linarith)

end HotSpots
