import HotSpots.Sobolev.Cylinder.OrthogonalInvolution

/-! A reflection-invariant linear functional is preserved by the even
projection and vanishes on the odd projection. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Involution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (J : E →L[ℝ] E) (M : E →L[ℝ] ℝ) (hM : ∀ u, M (J u) = M u)

include hM in
theorem mean_even (u : E) : M (even J u) = M u := by
  rw [even_apply]
  rw [map_smul, map_add, hM]
  simp only [smul_eq_mul]
  ring

include hM in
theorem mean_odd (u : E) : M (odd J u) = 0 := by
  rw [odd_apply]
  rw [map_smul, map_sub, hM, sub_self, smul_zero]

include hM in
theorem mean_of_odd (u : E) (hu : J u = -u) : M u = 0 := by
  have h := hM u
  rw [hu, map_neg] at h
  linarith

end HotSpots.Involution
