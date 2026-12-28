import HotSpots.Wings.Geometry.WingPotentialGeometry

/-! The actual constructed core extension, shifted on a neighborhood of the finite wing cylinder. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff NNReal

namespace HotSpots.Wing

variable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
  (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)

include hψ hcompact hb in
theorem shifted_core_extension {n : ℕ} (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) (m : ℝ) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ,
      LipschitzWith K E ∧ ConvexOn ℝ univ E ∧
      (∀ z, E (Cylinder.reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      ∀ z ∈ neighborhood n m, 1 ≤ E z := by
  obtain ⟨K, F, hL, hV, hA, hR, hS⟩ := CorePotential.core_extension hψ hcompact β d hb hn hD hN
  obtain ⟨s, hs⟩ := hS (neighborhood n m) (neighborhood_bounded n m)
  refine ⟨K, (fun z => F z + s), s, ?_, hV.add_const s, ?_, ?_, hs⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_add_right] using hL.dist_le_mul x y
  · intro z
    dsimp only
    rw [hR z]
  · intro z hz
    dsimp only
    rw [hA z hz]

end HotSpots.Wing
