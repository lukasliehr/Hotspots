import HotSpots.Wings.Transport.WingPureTransportWeight
import HotSpots.Wings.Transport.LipschitzTransportLimit

/-! Transport for uniformly convergent subsequences of actual, normalized
wing eigenfunctions. The pure-weight threshold is used only eventually. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

include hc hm hM hn hE

theorem normalized_subsequence_transport_on
    (he : ∀ z, E (Cylinder.reflection n z) = E z)
    {ell lambda M : ℕ → ℝ} {lambda0 : ℝ}
    (hEll : Tendsto ell atTop atTop) (hLambda : Tendsto lambda atTop (𝓝 lambda0))
    (F : ∀ j, graph (weight hc hm hM hn hE (ell j)))
    {f : ℕ → Space (n + 1) → ℝ} {phi : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hlim : TendstoUniformlyOn (fun j q => f j q / M j) phi atTop
      (closure (domain n m)))
    (hgood : ∀ᶠ j : ℕ in atTop,
      IsFormEigenfunction (weight hc hm hM hn hE (ell j)) (lambda j) (F j) ∧
      scalarMap (weight hc hm hM hn hE (ell j)) (F j)
        =ᵐ[(weight hc hm hM hn hE (ell j)).measure] f j ∧
      HasH1Gradient (domain n m) (fun q => f j q / M j)
        (fun q => (M j)⁻¹ • gradientMap (weight hc hm hM hn hE (ell j)) (F j) q) ∧
      LipschitzOnWith L (fun q => f j q / M j) (closure (domain n m)))
    {D : Set (Space (n + 1))} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hcD : Convex ℝ D) (hnD : D.Nonempty) (hsub : D ⊆ domain n m)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ q ∈ D, 4 + ε ≤ Cylinder.axial n q)
    (hr : ∀ q ∈ closure D, 0 < radial c m (Cylinder.transverse n q)) :
    ∀ᵐ q ∂volume.restrict D,
      Cylinder.axial n (gradient phi q) +
        ((Cylinder.axial n q - 4) / m ^ 2) *
          (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
            (Cylinder.transverse n (gradient phi q)) /
              radial c m (Cylinder.transverse n q)) = 0 := by
  have hsubcl : D ⊆ closure (domain n m) := hsub.trans subset_closure
  have hpure := potential_eq_mul_rightStiffPotential_eventually hc hm hM hE he hEll hε hz
    (fun q hq => (hsub hq).1.2.le)
    (fun q hq => ball_subset_closedBall (hsub hq).2)
  obtain ⟨C, B, hPsi, hGrad⟩ := rightStiffPotential_bounds_on hD hbD
    (fun q hq => (hr q hq).ne')
  have hlocal := WeakTransport.transport_of_eventually_lipschitz_compact_equations
    (Nat.succ_pos n) hD hbD hcD hnD
    (rightStiffPotential_contDiffOn (fun q hq => (hr q (subset_closure hq)).ne'))
    hPsi hGrad hEll hLambda (hlim.mono hsubcl) (L := L)
    (G := fun j q => (M j)⁻¹ •
      gradientMap (weight hc hm hM hn hE (ell j)) (F j) q) (by
      filter_upwards [hgood, hpure] with j hj hp
      exact ⟨hj.2.2.1.restrict hsub, hj.2.2.2.mono hsubcl,
        normalized_form_eigen_local_compact_equation hc hm hM hE hn
          (F j) hj.1 hj.2.1 hD hbD hsub hp⟩)
  exact right_transport_equation hD.measurableSet
    (fun q hq => by linarith [hz q hq])
    (fun q hq => hr q (subset_closure hq)) hlocal.2

end HotSpots.Wing
