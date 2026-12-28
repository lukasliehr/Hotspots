import HotSpots.Wings.SpectralLimit.WingZeroExtensionDistance
import HotSpots.Wings.Confinement.WingMassVanishing

/-! Core scalar convergence and wing confinement imply convergence in the actual varying probability L2 spaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

theorem zeroExtensionDistance_tendsto {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell)) (u : ScalarL2 V)
    (hcore : Tendsto (fun ell => scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell))) atTop (𝓝 u))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ell : ℝ in atTop,
      (∫ z, scalarMap (weight hc hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc hm hM hn hE ell) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE ell) (F ell) z‖ ^ 2 ∂probability hc hm hM hn hE ell) ≤ B) :
    Tendsto (fun ell => zeroExtensionDistance hc hm hM hn hE V ell (F ell) u) atTop (𝓝 0) := by
  have hPo : ∀ z ∈ CorePotential.core n, 0 ≤ E z := fun z hz => hP z (subset_closure hz)
  have hw := wing_mass_vanishing hc hm hM hn hE hEV he hP F hbound
  have hc0 : Tendsto (fun ell => ‖scalarMap V (coreRestriction hc hm hM hn hE V ell (F ell)) - u‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hcore.sub (tendsto_const_nhds (x := u))).norm.pow 2
  have hfactor : Tendsto (fun ell => a / normalization E c m ell) atTop (𝓝 (a / coreNormalization E)) :=
    tendsto_const_nhds.div (normalization_tendsto hc hm hM hn hE he hPo) (coreNormalization_pos hn hE.continuous).ne'
  have hlim := (hfactor.mul hc0).add hw
  simp only [mul_zero, zero_add] at hlim
  apply HotSpots.tendsto_zero_of_square
  exact hlim.congr (fun ell => (zeroExtensionDistance_square hc hm hM hn hE V ell hscale hPo (F ell) u).symm)

end HotSpots.Wing
