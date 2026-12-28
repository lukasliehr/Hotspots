import HotSpots.Heat.Approximation.WeightedAmbientWeakCompactness
import HotSpots.Heat.Approximation.HilbertWeakMaps

/-! Scaling the gradient coordinate in the actual weighted L2 ambient space. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D)

def ambientScale (c : ℝ) : Ambient W →L[ℝ] Ambient W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 W) (VectorL2 W)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (ScalarL2 W) (VectorL2 W)).prod
      (c • WithLp.sndL 2 ℝ (ScalarL2 W) (VectorL2 W)))

theorem ambientScale_fst (c : ℝ) (u : Ambient W) : (ambientScale W c u).fst = u.fst := rfl
theorem ambientScale_snd (c : ℝ) (u : Ambient W) : (ambientScale W c u).snd = c • u.snd := rfl

theorem ambientScale_inv (c : ℝ) (hc : c ≠ 0) (u : Ambient W) :
    ambientScale W c⁻¹ (ambientScale W c u) = u := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · change c⁻¹ • (c • u.snd) = u.snd
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem ambientScale_norm_sq (c : ℝ) (u : Ambient W) :
    ‖ambientScale W c u‖ ^ 2 = ‖u.fst‖ ^ 2 + c ^ 2 * ‖u.snd‖ ^ 2 :=
  scaledPair_norm_sq W c u.fst u.snd

theorem ambientScale_inner (c : ℝ) (u v : Ambient W) :
    inner ℝ (ambientScale W c u) (ambientScale W c v) =
      inner ℝ u.fst v.fst + c ^ 2 * inner ℝ u.snd v.snd := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ u.fst v.fst + inner ℝ (c • u.snd) (c • v.snd) = _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem weak_unscale {c : ℝ} (hc : c ≠ 0) {z : ℕ → Ambient W} {u : Ambient W}
    (h : HilbertWeak.WeakConverges (fun j => ambientScale W c (z j)) (ambientScale W c u)) :
    HilbertWeak.WeakConverges z u := by
  have ht := h.map (ambientScale W c⁻¹)
  simpa only [ambientScale_inv W c hc] using ht

end HotSpots.WeightedSobolev
