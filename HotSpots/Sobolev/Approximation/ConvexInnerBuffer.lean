import HotSpots.Definitions

/-! Uniform room for mollification after contracting a bounded convex domain. -/

noncomputable section
set_option autoImplicit false
open Set Metric

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

def homothety (a : Space d) (t : ℝ) (x : Space d) : Space d := a + t • (x - a)

theorem homothety_continuous (a : Space d) (t : ℝ) : Continuous (homothety a t) :=
  continuous_const.add ((continuous_id.sub continuous_const).const_smul t)

theorem homothety_lipschitz (a : Space d) (t : ℝ) :
    LipschitzWith ‖t‖₊ (homothety a t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : homothety a t x - homothety a t y = t • (x - y) := by
    unfold homothety
    module
  simp only [dist_eq_norm, h, norm_smul, coe_nnnorm, le_refl]

theorem homothety_inverse (a : Space d) {t : ℝ} (ht : t ≠ 0) (x : Space d) :
    homothety a t⁻¹ (homothety a t x) = x := by
  simp [homothety, smul_smul, ht]

theorem homothety_preimage_isBounded (a : Space d) {t : ℝ} (ht : t ≠ 0)
    (hK : Bornology.IsBounded K) : Bornology.IsBounded (homothety a t ⁻¹' K) := by
  apply ((homothety_lipschitz a t⁻¹).isBounded_image hK).subset
  intro x hx
  exact ⟨homothety a t x, hx, homothety_inverse a ht x⟩

theorem homothety_preimage_isOpen (a : Space d) (t : ℝ) (hK : IsOpen K) :
    IsOpen (homothety a t ⁻¹' K) := hK.preimage (homothety_continuous a t)

theorem homothety_preimage_convex (a : Space d) (t : ℝ) (hK : Convex ℝ K) :
    Convex ℝ (homothety a t ⁻¹' K) := by
  have heq : homothety a t = (AffineMap.homothety a t : Space d → Space d) := by
    funext x
    rw [AffineMap.homothety_apply]
    exact add_comm _ _
  rw [heq]
  exact hK.affine_preimage (AffineMap.homothety a t)

/-- The contracted closure has the full open ball margin `(1-t)r`. -/
theorem homothety_add_mem (hK : IsOpen K) (hc : Convex ℝ K)
    {a x z : Space d} {r t : ℝ} (hball : ball a r ⊆ K)
    (ht : 0 ≤ t) (ht1 : t < 1) (hx : x ∈ closure K) (hz : ‖z‖ < (1 - t) * r) :
    homothety a t x + z ∈ K := by
  have hs : 0 < 1 - t := sub_pos.mpr ht1
  have hb : a + (1 - t)⁻¹ • z ∈ ball a r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)]
    exact (inv_mul_lt_iff₀ hs).mpr hz
  have hi := hc.combo_interior_closure_mem_interior
    (by rw [hK.interior_eq]; exact hball hb) hx hs ht (by ring : (1 - t) + t = 1)
  apply interior_subset
  convert hi using 1
  unfold homothety
  rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  module

theorem homothety_mem (hc : Convex ℝ K)
    {a x : Space d} (ha : a ∈ K) (hx : x ∈ K) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : homothety a t x ∈ K := by
  have hi := hc ha hx (sub_nonneg.mpr ht1) ht (by ring : (1 - t) + t = 1)
  convert hi using 1
  unfold homothety
  module

def bufferRadius (r t : ℝ) : ℝ := (1 - t) * r / (2 * t)

theorem bufferRadius_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht1 : t < 1) :
    0 < bufferRadius r t := div_pos (mul_pos (sub_pos.mpr ht1) hr) (by positivity)

/-- The closed uniform buffer, including its endpoints, lies in the expanded domain. -/
theorem closure_add_closedBall_subset (hK : IsOpen K) (hc : Convex ℝ K)
    {a : Space d} {r t : ℝ} (hr : 0 < r) (hball : ball a r ⊆ K)
    (ht : 0 < t) (ht1 : t < 1) :
    ∀ x ∈ closure K, ∀ h ∈ closedBall (0 : Space d) (bufferRadius r t),
      x + h ∈ homothety a t ⁻¹' K := by
  intro x hx h hh
  have hh' : ‖h‖ ≤ bufferRadius r t := by simpa only [mem_closedBall, dist_zero_right] using hh
  have hrad : t * bufferRadius r t = (1 - t) * r / 2 := by
    unfold bufferRadius
    field_simp
  have hz : ‖t • h‖ < (1 - t) * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc
      t * ‖h‖ ≤ t * bufferRadius r t := mul_le_mul_of_nonneg_left hh' ht.le
      _ = (1 - t) * r / 2 := hrad
      _ < (1 - t) * r := by nlinarith [mul_pos (sub_pos.mpr ht1) hr]
  have hi := homothety_add_mem hK hc hball ht.le ht1 hx hz
  change homothety a t (x + h) ∈ K
  convert hi using 1
  unfold homothety
  module

end HotSpots.ConvexDomain
