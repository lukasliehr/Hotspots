import HotSpots.Wings.Geometry.WingPotentialBasics

/-! Regularity of the maximum of the core extension and the wing barrier. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots.Wing

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)

include hc hm hM in
theorem productPotential_convex {E : ℝ × Space n → ℝ} (hE : ConvexOn ℝ univ E)
    {ell : ℝ} (hell : 0 ≤ ell) (T : ℝ) :
    ConvexOn ℝ (compactProduct n T) (productPotential E c m ell) :=
  (hE.subset (subset_univ _) (compactProduct_convex n T)).sup (productBarrier_convex hc hm hM hell T)

include hc hm hM in
theorem productPotential_lipschitzOn {E : ℝ × Space n → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (ell T : ℝ) : ∃ L : ℝ≥0, LipschitzOnWith L (productPotential E c m ell) (compactProduct n T) := by
  obtain ⟨J, hJ⟩ := productBarrier_lipschitzOn hc hm hM ell T
  refine ⟨max K J, lipschitzOnWith_iff_restrict.mpr ?_⟩
  exact hE.lipschitzOnWith.to_restrict.max hJ.to_restrict

end HotSpots.Wing
