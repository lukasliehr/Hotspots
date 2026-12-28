import HotSpots.Sobolev.WeakGradient.DomainSobolev

/-! The algebraic even/odd projections of an involution, and orthogonality
for every inner-product pairing preserved by that involution. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Involution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = u)

def even : E →L[ℝ] E := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + J)
def odd : E →L[ℝ] E := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E - J)

theorem even_apply (u : E) : even J u = (2 : ℝ)⁻¹ • (u + J u) := rfl
theorem odd_apply (u : E) : odd J u = (2 : ℝ)⁻¹ • (u - J u) := rfl

theorem even_add_odd (u : E) : even J u + odd J u = u := by
  rw [even_apply, odd_apply]
  module

include hJ in
theorem reflect_even (u : E) : J (even J u) = even J u := by
  rw [even_apply, map_smul, map_add, hJ]
  module

include hJ in
theorem reflect_odd (u : E) : J (odd J u) = - odd J u := by
  rw [odd_apply, map_smul, map_sub, hJ]
  module

theorem even_of_fixed {u : E} (hu : J u = u) : even J u = u := by
  rw [even_apply, hu]
  module

theorem odd_of_fixed {u : E} (hu : J u = u) : odd J u = 0 := by
  rw [odd_apply, hu, sub_self, smul_zero]

theorem even_of_negated {u : E} (hu : J u = -u) : even J u = 0 := by
  rw [even_apply, hu, add_neg_cancel, smul_zero]

theorem odd_of_negated {u : E} (hu : J u = -u) : odd J u = u := by
  rw [odd_apply, hu]
  module

include hJ in
theorem even_idempotent (u : E) : even J (even J u) = even J u :=
  even_of_fixed J (reflect_even J hJ u)

include hJ in
theorem odd_idempotent (u : E) : odd J (odd J u) = odd J u :=
  odd_of_negated J (reflect_odd J hJ u)

include hJ in
theorem odd_even (u : E) : odd J (even J u) = 0 :=
  odd_of_fixed J (reflect_even J hJ u)

include hJ in
theorem even_odd (u : E) : even J (odd J u) = 0 :=
  even_of_negated J (reflect_odd J hJ u)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : E →L[ℝ] H)
  (hL : ∀ u v, inner ℝ (L (J u)) (L (J v)) = inner ℝ (L u) (L v))

include hJ hL in
theorem selfadjoint_pairing (u v : E) : inner ℝ (L (J u)) (L v) = inner ℝ (L u) (L (J v)) := by
  simpa only [hJ] using hL u (J v)

include hL in
theorem opposite_pairing {u v : E} (hu : J u = u) (hv : J v = -v) : inner ℝ (L u) (L v) = 0 := by
  have h := hL u v
  rw [hu, hv, map_neg, inner_neg_right] at h
  linarith

include hJ hL in
theorem even_odd_pairing (u v : E) : inner ℝ (L (even J u)) (L (odd J v)) = 0 :=
  opposite_pairing J L hL (reflect_even J hJ u) (reflect_odd J hJ v)

include hJ hL in
theorem squared_norm_split (u : E) : ‖L u‖ ^ 2 = ‖L (even J u)‖ ^ 2 + ‖L (odd J u)‖ ^ 2 := by
  have he : L u = L (even J u) + L (odd J u) := by rw [← map_add, even_add_odd]
  rw [he, norm_add_sq_real, even_odd_pairing J hJ L hL, mul_zero, add_zero]

end HotSpots.Involution
