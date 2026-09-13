import HotSpots.Foundations.ExtremaLimits

/-! A uniformly vanishing bounded family admits one nonnegative vanishing error sequence. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace HotSpots

theorem exists_uniform_vanishing_majorant (P : ℕ → ℝ → Prop)
    (hbound : ∀ n x, P n x → x ≤ 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, P n x → x < ε) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧
      ∀ n x, P n x → x ≤ r n := by
  let S := fun n => {x : ℝ | x = 0 ∨ P n x}
  let r := fun n => sSup (S n)
  have hne : ∀ n, (S n).Nonempty := fun n => ⟨0, Or.inl rfl⟩
  have hb : ∀ n, BddAbove (S n) := by
    intro n
    refine ⟨1, ?_⟩
    intro x hx
    exact hx.elim (fun h => h ▸ zero_le_one) (hbound n x)
  have hr0 : ∀ n, 0 ≤ r n := fun n => le_csSup (hb n) (Or.inl rfl)
  refine ⟨r, ?_, hr0, fun n x hx => le_csSup (hb n) (Or.inr hx)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (hr0 n)
  · intro b hb0
    filter_upwards [hsmall (b / 2) (half_pos hb0)] with n hn
    apply lt_of_le_of_lt _ (half_lt_self hb0)
    apply csSup_le (hne n)
    intro x hx
    exact hx.elim (fun h => h ▸ (half_pos hb0).le) (fun h => (hn x h).le)

end HotSpots
