import HotSpots.Wings.Geometry.WingPotentialGeometry
import HotSpots.Wings.Confinement.WingDensity
import HotSpots.Wings.Transport.WingTransportLimit
import HotSpots.Regularity.Elliptic.WeightedNeumannEquation

/-! Eventual identification of the actual wing density with the stiff
transport weight on regions a fixed positive distance from the core. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

include hc hm hM hE

/-- On any right-wing region separated from the attaching face by `ε`, the
maximum potential eventually is exactly stiffness times the transport
potential. -/
theorem potential_eq_mul_rightStiffPotential_eventually
    (he : ∀ z, E (Cylinder.reflection n z) = E z)
    {ell : ℕ → ℝ} (hEll : Tendsto ell atTop atTop)
    {ε : ℝ} (hε : 0 < ε) {D : Set (Space (n + 1))}
    (hzlow : ∀ q ∈ D, 4 + ε ≤ Cylinder.axial n q)
    (hzupper : ∀ q ∈ D, Cylinder.axial n q ≤ 4 + length m)
    (hy : ∀ q ∈ D,
      Cylinder.transverse n q ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    ∀ᶠ j : ℕ in atTop, ∀ q ∈ D,
      potential E c m (ell j) q = ell j * rightStiffPotential n c m q := by
  obtain ⟨C, hC, hPure⟩ :=
    potential_pure_threshold hc hm hM hE.continuous he
  have hsmallReal : Tendsto (fun t : ℝ => C / Real.sqrt t) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
  have hsmall : Tendsto (fun j => C / Real.sqrt (ell j)) atTop (𝓝 0) :=
    hsmallReal.comp hEll
  filter_upwards [hEll.eventually (eventually_gt_atTop (0 : ℝ)),
    hsmall.eventually (Iio_mem_nhds hε)] with j hj hCε
  intro q hq
  let z := Cylinder.axial n q - 4
  let y := Cylinder.transverse n q
  have hz : z ∈ Icc (C / Real.sqrt (ell j)) (length m) := by
    constructor
    · exact hCε.le.trans (by dsimp only [z]; linarith [hzlow q hq])
    · dsimp only [z]
      linarith [hzupper q hq]
  have hp := (hPure (ell j) hj z hz y (hy q hq)).1
  have hpoint : Cylinder.point n (4 + z, y) = q := by
    dsimp only [z, y]
    rw [show 4 + (Cylinder.axial n q - 4) = Cylinder.axial n q by ring]
    exact Cylinder.point_coordinate n q
  rw [hpoint] at hp
  rw [hp]
  unfold rightStiffPotential
  dsimp only [z, y]
  ring

/-- On a region where the actual potential is purely stiff, an actual form
eigenfunction gives the compactly supported local equation for its
maximum-normalized representative and gradient. -/
theorem normalized_form_eigen_local_compact_equation
    (hn : 0 < n) {ell lambda M : ℝ}
    (F : WeightedSobolev.graph (weight hc hm hM hn hE ell))
    (hF : WeightedSobolev.IsFormEigenfunction
      (weight hc hm hM hn hE ell) lambda F)
    {f : Space (n + 1) → ℝ}
    (hrep : WeightedSobolev.scalarMap (weight hc hm hM hn hE ell) F
      =ᵐ[(weight hc hm hM hn hE ell).measure] f)
    {D : Set (Space (n + 1))} (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (hsub : D ⊆ domain n m)
    (hpure : ∀ q ∈ D,
      potential E c m ell q = ell * rightStiffPotential n c m q) :
    ∀ (v : Space (n + 1) → ℝ) (Q : Space (n + 1) → Space (n + 1)),
      HasH1Gradient D v Q → HasCompactSupport v → tsupport v ⊆ D →
      (∫ q in D, Real.exp (-ell * rightStiffPotential n c m q) *
        inner ℝ ((M)⁻¹ •
          WeightedSobolev.gradientMap (weight hc hm hM hn hE ell) F q) (Q q)) =
        lambda * ∫ q in D,
          Real.exp (-ell * rightStiffPotential n c m q) * (f q / M) * v q := by
  intro v Q hv hvc hvs
  have hraw := WeightedSobolev.form_eigen_local_compact_equation
    (weight hc hm hM hn hE ell) (weight_density hc hm hM hn hE ell)
    F hF hrep hD hbD hsub v Q hv hvc hvs
  have hdensity :
      (fun q => density E c m ell q) =ᵐ[volume.restrict D]
        (fun q => Real.exp (-ell * rightStiffPotential n c m q)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with q hq
    rw [density, hpure q hq]
    congr 1
    ring
  have hraw' :
      (∫ q in D, Real.exp (-ell * rightStiffPotential n c m q) *
        inner ℝ (WeightedSobolev.gradientMap
          (weight hc hm hM hn hE ell) F q) (Q q)) =
        lambda * ∫ q in D,
          Real.exp (-ell * rightStiffPotential n c m q) * f q * v q := by
    calc
      _ = ∫ q in D, density E c m ell q *
          inner ℝ (WeightedSobolev.gradientMap
            (weight hc hm hM hn hE ell) F q) (Q q) := by
        apply integral_congr_ae
        filter_upwards [hdensity] with q hq
        rw [hq]
      _ = lambda * ∫ q in D, density E c m ell q * f q * v q := hraw
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hdensity] with q hq
        rw [hq]
  calc
    (∫ q in D, Real.exp (-ell * rightStiffPotential n c m q) *
        inner ℝ ((M)⁻¹ • WeightedSobolev.gradientMap
          (weight hc hm hM hn hE ell) F q) (Q q)) =
      M⁻¹ * ∫ q in D, Real.exp (-ell * rightStiffPotential n c m q) *
        inner ℝ (WeightedSobolev.gradientMap
          (weight hc hm hM hn hE ell) F q) (Q q) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun q => by
          change Real.exp (-ell * rightStiffPotential n c m q) *
              inner ℝ (M⁻¹ • WeightedSobolev.gradientMap
                (weight hc hm hM hn hE ell) F q) (Q q) =
            M⁻¹ * (Real.exp (-ell * rightStiffPotential n c m q) *
              inner ℝ (WeightedSobolev.gradientMap
                (weight hc hm hM hn hE ell) F q) (Q q))
          rw [real_inner_smul_left]
          ring
    _ = M⁻¹ * (lambda * ∫ q in D,
        Real.exp (-ell * rightStiffPotential n c m q) * f q * v q) := by
          rw [hraw']
    _ = lambda * (M⁻¹ * ∫ q in D,
        Real.exp (-ell * rightStiffPotential n c m q) * f q * v q) := by ring
    _ = lambda * ∫ q in D,
        Real.exp (-ell * rightStiffPotential n c m q) * (f q / M) * v q := by
          congr 1
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall fun q => by
            change M⁻¹ * (Real.exp (-ell * rightStiffPotential n c m q) *
                f q * v q) =
              Real.exp (-ell * rightStiffPotential n c m q) * (f q / M) * v q
            rw [div_eq_mul_inv]
            ring

end HotSpots.Wing
