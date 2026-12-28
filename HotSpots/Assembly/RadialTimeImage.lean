import HotSpots.Barrel.HeatLift.PolynomialBarrelFixedPullback

/-! The fixed radial pullback covers every base point at every time in the full interval. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots.Barrel

theorem radial_time_image {X : Type*} (S : Set X) {T : ℝ} (hT : 0 < T) :
    (fun z : X × ℝ => (T * (1 - z.2 ^ 2), z.1)) '' (S ×ˢ Icc 0 1) = Icc 0 T ×ˢ S := by
  ext z
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    exact ⟨⟨mul_nonneg hT.le (sub_nonneg.mpr hs2), by nlinarith [sq_nonneg s]⟩, hx⟩
  · rintro ⟨ht, hx⟩
    have hq : 0 ≤ 1 - z.1 / T := sub_nonneg.mpr ((div_le_one hT).mpr ht.2)
    have hq1 : 1 - z.1 / T ≤ 1 := by linarith [div_nonneg ht.1 hT.le]
    refine ⟨(z.2, Real.sqrt (1 - z.1 / T)), ⟨hx, Real.sqrt_nonneg _, ?_⟩, ?_⟩
    · exact (Real.sqrt_le_one).mpr hq1
    · apply Prod.ext
      · dsimp only
        rw [Real.sq_sqrt hq]
        field_simp
        ring
      · rfl

theorem radial_heat_image {X : Type*} (S : Set X) {T : ℝ} (hT : 0 < T) (F : ℝ × X → ℝ) :
    (fun z : X × ℝ => F (T * (1 - z.2 ^ 2), z.1)) '' (S ×ˢ Icc 0 1) = F '' (Icc 0 T ×ˢ S) := by
  rw [← radial_time_image S hT, image_image]

end HotSpots.Barrel
