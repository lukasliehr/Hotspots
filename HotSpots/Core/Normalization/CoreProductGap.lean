import HotSpots.Core.Normalization.CoreProductDensity
import HotSpots.Core.ProductMixing.ProductCylinderSpectralGap
import HotSpots.Core.Normalization.FormEnergyConcentration
import HotSpots.Core.SpectralGap.CoreMixedActual
import HotSpots.Core.Normalization.CylinderEnergyConcentration

/-! Dimension-independent spectral gap of the actual reference product. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open WeightedSobolev Cylinder ProductCylinderWeight

theorem uniform_gap {A : ℝ} (hA : 0 < A) :
    ∃ ε₀ γ : ℝ, 0 < ε₀ ∧ 0 < γ ∧ ∀ ε ∈ Icc 0 ε₀, ∀ (n : ℕ) (hn : 0 < n),
      let W := weight hA ε hn (ProductGaussian.core_radius_pos hn)
      mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W 0 =
        IntervalPerturbation.mixedValue hA 2 ε 0 ∧
      IntervalPerturbation.mixedValue hA 2 ε 0 + γ ≤
        mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W 1 := by
  obtain ⟨ε₀, L, γ, hε₀, _, hγ, hdata⟩ := IntervalPerturbation.uniform_mixed_gap hA 2
  refine ⟨ε₀, min γ 2, hε₀, lt_min hγ (by norm_num), ?_⟩
  intro ε hε n hn
  cases n with
  | zero => omega
  | succ k =>
    have hgap : γ ≤ Interval.mixedValue hA (intervalWeight hA 2 ε) 1 -
        Interval.mixedValue hA (intervalWeight hA 2 ε) 0 := by
      simpa only [intervalWeight, IntervalPerturbation.probabilityWeight_mixedValue] using (hdata ε hε).2
    have hh := GaussianProductCylinder.gaussian_product_ground_and_next_gap (a := 2) (ε := ε)
      hA (lt_min hγ (by norm_num)) hgap k
    simpa only [weight, GaussianBall.ouWeight, GaussianBall.ouDomain, GaussianBall.radius,
      intervalWeight, IntervalPerturbation.probabilityWeight_mixedValue] using hh

theorem projection_energy_bound {A : ℝ} (hA : 0 < A) (ε : ℝ) {n : ℕ} (hn : 0 < n)
    {γ base : ℝ}
    (hzero : mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))
      (weight hA ε hn (ProductGaussian.core_radius_pos hn)) 0 = base)
    (hgap : base + γ ≤ mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))
      (weight hA ε hn (ProductGaussian.core_radius_pos hn)) 1)
    (u : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))
      (weight hA ε hn (ProductGaussian.core_radius_pos hn))) :
    let W := weight hA ε hn (ProductGaussian.core_radius_pos hn)
    let s := mixedSpectrum hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W
    γ * ‖scalarMap W u.val - Spectral.groundProjection s.basis (scalarMap W u.val)‖ ^ 2 ≤
      energy W u.val u.val - base * ‖scalarMap W u.val‖ ^ 2 := by
  let W := weight hA ε hn (ProductGaussian.core_radius_pos hn)
  have hgap' : mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W 0 + γ ≤
      mixedValue hA isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W 1 := by rwa [hzero]
  have h := mixed_energy_concentration hA isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W hgap' u
  rwa [hzero] at h

end HotSpots.CoreProduct
