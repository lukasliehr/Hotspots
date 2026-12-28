import HotSpots.Regularity.DifferenceQuotients.GraphShearDerivative

/-! The inverse graph chart is the shear with the negative graph function. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.GraphShear
variable {n : ℕ}

theorem initial_map (γ : Space n → ℝ) (x : Space (n + 1)) : initial n (map γ x) = initial n x := by
  ext i
  simp only [initial_apply, map_init]

theorem map_neg_map (γ : Space n → ℝ) (x : Space (n + 1)) : map (-γ) (map γ x) = x := by
  rw [map_eq_add (-γ), initial_map, map_eq_add γ]
  simp only [Pi.neg_apply, neg_smul]
  abel

theorem map_map_neg (γ : Space n → ℝ) (x : Space (n + 1)) : map γ (map (-γ) x) = x := by
  simpa only [neg_neg] using map_neg_map (-γ) x

theorem inverse_apply {γ : Space n → ℝ} (hγ : Continuous γ) (x : Space (n + 1)) :
    (homeomorph hγ).symm x = map (-γ) x := by
  apply (homeomorph hγ).injective
  rw [Homeomorph.apply_symm_apply]
  exact (map_map_neg γ x).symm

theorem inverse_smooth {γ : Space n → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (homeomorph hγ.continuous).symm := by
  have he : (homeomorph hγ.continuous).symm = map (-γ) := funext (inverse_apply hγ.continuous)
  rw [he]
  exact contDiff hγ.neg

theorem inverse_preserving {γ : Space n → ℝ} (hγ : Continuous γ) :
    MeasurePreserving (homeomorph hγ).symm volume volume := by
  have he : (homeomorph hγ).symm = map (-γ) := funext (inverse_apply hγ)
  rw [he]
  exact preserving hγ.neg

end HotSpots.GraphShear
