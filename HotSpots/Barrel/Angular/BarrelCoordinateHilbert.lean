import HotSpots.Barrel.Geometry.BarrelCoordinates

/-! Exact Euclidean inner-product splitting under the barrel coordinates. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Barrel

def blockIsometry (k p : ℕ) : Space (k + p) ≃ₗᵢ[ℝ] WithLp 2 (Space k × Space p) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin k ⊕ Fin p => ℝ))

theorem blockIsometry_ofLp (k p : ℕ) (z : Space (k + p)) :
    WithLp.ofLp (blockIsometry k p z) = coordinates k p z := rfl

theorem coordinates_norm_square (k p : ℕ) (z : Space (k + p)) :
    ‖z‖ ^ 2 = ‖(coordinates k p z).1‖ ^ 2 + ‖(coordinates k p z).2‖ ^ 2 := by
  rw [← (blockIsometry k p).norm_map z, WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem coordinates_inner (k p : ℕ) (z v : Space (k + p)) :
    inner ℝ z v = inner ℝ (coordinates k p z).1 (coordinates k p v).1 +
      inner ℝ (coordinates k p z).2 (coordinates k p v).2 := by
  rw [← (blockIsometry k p).inner_map_map z v, WithLp.prod_inner_apply]
  rfl

def baseMap (k p : ℕ) : Space (k + p) →L[ℝ] Space k :=
  (ContinuousLinearMap.fst ℝ (Space k) (Space p)).comp (coordinates k p).toContinuousLinearMap

def fiberMap (k p : ℕ) : Space (k + p) →L[ℝ] Space p :=
  (ContinuousLinearMap.snd ℝ (Space k) (Space p)).comp (coordinates k p).toContinuousLinearMap

theorem baseMap_apply (k p : ℕ) (z : Space (k + p)) : baseMap k p z = (coordinates k p z).1 := rfl
theorem fiberMap_apply (k p : ℕ) (z : Space (k + p)) : fiberMap k p z = (coordinates k p z).2 := rfl

theorem baseMap_norm_le (k p : ℕ) (z : Space (k + p)) : ‖baseMap k p z‖ ≤ ‖z‖ := by
  have h := coordinates_norm_square k p z
  change ‖(coordinates k p z).1‖ ≤ ‖z‖
  nlinarith [norm_nonneg (coordinates k p z).1, norm_nonneg z, sq_nonneg ‖(coordinates k p z).2‖]

theorem fiberMap_norm_le (k p : ℕ) (z : Space (k + p)) : ‖fiberMap k p z‖ ≤ ‖z‖ := by
  have h := coordinates_norm_square k p z
  change ‖(coordinates k p z).2‖ ≤ ‖z‖
  nlinarith [norm_nonneg (coordinates k p z).2, norm_nonneg z, sq_nonneg ‖(coordinates k p z).1‖]

end HotSpots.Barrel
