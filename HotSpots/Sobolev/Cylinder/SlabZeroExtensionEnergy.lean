import HotSpots.Sobolev.Cylinder.WeightedSlabZeroExtension
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Zero extension preserves weighted norms and energy exactly. Pairing with
any full graph element agrees with pairing its restriction with the test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab a b B))

variable (V : Weight (slab c b B))
  (hV : V.measure = (rightSlabWeight hac.le W).measure)
include hV
local notation "hsub" => slab_mono (a := c) (b := b) (c := a) (e := b) hac.le le_rfl

variable (u : graph V) (h0 : weightedSlabTrace hcb ho hb hc hn false V u = 0)
include u h0

theorem zeroExtension_scalar_pairing (F : graph W) :
    inner ℝ (scalarMap W F) (scalarMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)) =
      inner ℝ (scalarMap V (restrictTo W V hsub F)) (scalarMap V u) := by
  rw [scalar_inner_integral W, scalar_inner_integral V]
  have hfi := (Lp.memLp (scalarMap W F)).integrable_mul
    (Lp.memLp (scalarMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)))
  change Integrable (fun z => scalarMap W F z *
    scalarMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) z) W.measure at hfi
  rw [weighted_slab_integral_eq_right hac.le hcb.le W hfi (by
    filter_upwards [weightedZeroRightExtension_scalar_left hac hcb ho hb hc hn W V u h0
      (leftSlabWeight hcb.le W)] with z hz
    rw [hz, mul_zero]), ← hV]
  apply integral_congr_ae
  filter_upwards [weightedZeroRightExtension_scalar_right hac hcb ho hb hc hn W V u h0,
    restrictTo_scalar W V hsub F] with z hz hFz
  rw [hz, hFz]

theorem zeroExtension_energy_pairing (F : graph W) :
    energy W F (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) =
      energy V (restrictTo W V hsub F) u := by
  rw [energy_integral W, energy_integral V]
  have hfi := L2.integrable_inner (𝕜 := ℝ) (gradientMap W F)
    (gradientMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0))
  rw [weighted_slab_integral_eq_right hac.le hcb.le W hfi (by
    filter_upwards [weightedZeroRightExtension_gradient_left hac hcb ho hb hc hn W V u h0
      (leftSlabWeight hcb.le W)] with z hz
    rw [hz, inner_zero_right]), ← hV]
  apply integral_congr_ae
  filter_upwards [weightedZeroRightExtension_gradient_right hac hcb ho hb hc hn W V u h0,
    restrictTo_gradient W V hsub F] with z hz hFz
  rw [hz, hFz]

theorem zeroExtension_scalar_norm_sq :
    ‖scalarMap W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)‖ ^ 2 = ‖scalarMap V u‖ ^ 2 := by
  have h := zeroExtension_scalar_pairing hac hcb ho hb hc hn W V hV u h0
    (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)
  rw [restrict_weightedZeroRightExtension, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact h

theorem zeroExtension_energy :
    energy W (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)
      (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0) = energy V u u := by
  have h := zeroExtension_energy_pairing hac hcb ho hb hc hn W V hV u h0
    (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)
  rwa [restrict_weightedZeroRightExtension] at h

theorem zeroExtension_graph_norm :
    ‖weightedZeroRightExtension hac hcb ho hb hc hn W V u h0‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hW := graph_inner W
    (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)
    (weightedZeroRightExtension hac hcb ho hb hc hn W V u h0)
  have hvInner := graph_inner V u u
  simp only [real_inner_self_eq_norm_sq] at hW hvInner
  rw [hW, zeroExtension_scalar_norm_sq hac hcb ho hb hc hn W V hV u h0,
    zeroExtension_energy hac hcb ho hb hc hn W V hV u h0, ← hvInner]

end HotSpots.Cylinder
