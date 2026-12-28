import HotSpots.Definitions

/-! The strict spectral separation argument for two orthogonal components. -/

set_option autoImplicit false

namespace HotSpots.ParityGap

theorem lower_bound (lowest gap a b normSq energy : ℝ)
    (hgap : lowest ≤ gap) (ha : 0 ≤ a) (hsplit : normSq = a + b)
    (henergy : gap * a + lowest * b ≤ energy) : lowest * normSq ≤ energy := by
  calc
    _ = lowest * a + lowest * b := by rw [hsplit, mul_add]
    _ ≤ gap * a + lowest * b := add_le_add (mul_le_mul_of_nonneg_right hgap ha) le_rfl
    _ ≤ energy := henergy

theorem first_component_zero (lowest gap a b normSq energy : ℝ)
    (hgap : lowest < gap) (ha : 0 ≤ a) (hsplit : normSq = a + b)
    (henergy : gap * a + lowest * b ≤ energy) (heigen : energy = lowest * normSq) : a = 0 := by
  rw [heigen, hsplit] at henergy
  have h : (gap - lowest) * a ≤ 0 := by nlinarith [henergy]
  have hn : a ≤ 0 := by
    by_contra hnot
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hgap) (lt_of_not_ge hnot))
  exact le_antisymm hn ha

theorem eigenvalue_lower (lowest value normSq energy : ℝ)
    (hn : 0 < normSq) (henergy : lowest * normSq ≤ energy) (heigen : energy = value * normSq) :
    lowest ≤ value :=
  (mul_le_mul_iff_left₀ hn).mp (henergy.trans_eq heigen)

end HotSpots.ParityGap
