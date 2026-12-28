import HotSpots.Barrel.HeatLift.ConstantDensityEigenGradient
import HotSpots.Barrel.RadialSpectrum.BarrelUnweightedSpectrum

/-! Continuous Lipschitz representatives for the actual normalized
unweighted polynomial-barrel eigenfunctions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k p : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} (hT : 0 < T) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))

include hT hp hMp in
theorem barrelWeight_constant_density :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Space (k + p),
      ((B.barrelWeight hT p hp hMp).density z : ℝ) = c := by
  let K := Barrel.domain p D (radius p T B.potential)
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa [K] using
      (B.barrel_domain hT p hp hMp).2.2.1.measure_lt_top (μ := volume)⟩
  let W0 := (BaseWeight.one D).onBarrel p B.domain.2.1
    (radius_continuousOn p T B.continuous)
  let cNN : ℝ≥0 := (W0.measure univ).toNNReal⁻¹
  have hmass0 : W0.measure univ ≠ 0 :=
    W0.mass_ne_zero (BaseWeight.barrel_volume_ne_zero p B.domain.2.1
      (radius_continuousOn p T B.continuous) (B.barrel_domain hT p hp hMp).1)
  have hmassTop : W0.measure univ ≠ ⊤ := W0.mass_lt_top.ne
  have hcNN : 0 < cNN := inv_pos.mpr (ENNReal.toNNReal_pos hmass0 hmassTop)
  refine ⟨(cNN : ℝ), hcNN, ?_⟩
  intro z
  change ((cNN * (1 : ℝ≥0) : ℝ≥0) : ℝ) = (cNN : ℝ)
  simp

include hT hp hMp in
theorem actual_barrel_eigen_gradient
    {nu : ℝ} (hnu : 0 < nu)
    {u : graph (B.barrelWeight hT p hp hMp)}
    (hu : IsFormEigenfunction (B.barrelWeight hT p hp hMp) nu u) :
    ClosureLipschitz (B.barrelWeight hT p hp hMp)
      ⟨Real.sqrt (Real.exp 1 * nu) *
        (eLpNorm (scalarMap (B.barrelWeight hT p hp hMp) u) (⊤ : ENNReal)
          (B.barrelWeight hT p hp hMp).measure).toReal, by positivity⟩
      (eLpNorm (scalarMap (B.barrelWeight hT p hp hMp) u) (⊤ : ENNReal)
        (B.barrelWeight hT p hp hMp).measure).toReal
      (scalarMap (B.barrelWeight hT p hp hMp) u) ∧
    eLpNorm (gradientMap (B.barrelWeight hT p hp hMp) u) (⊤ : ENNReal)
      (B.barrelWeight hT p hp hMp).measure ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1 * nu) *
        (eLpNorm (scalarMap (B.barrelWeight hT p hp hMp) u) (⊤ : ENNReal)
          (B.barrelWeight hT p hp hMp).measure).toReal) := by
  obtain ⟨c, hc, hconst⟩ := B.barrelWeight_constant_density hT hp hMp
  apply actual_neumann_eigen_gradient_of_constant_density
    (B.barrelWeight hT p hp hMp) (by omega : 0 < k + p)
    (domain_open p B.domain.2.1 (radius_continuousOn p T B.continuous))
    (B.barrel_domain hT p hp hMp).2.2.1
    (B.barrel_domain hT p hp hMp).2.2.2
    (B.barrel_domain hT p hp hMp).1 hc
  · exact Eventually.of_forall hconst
  · exact hnu
  · exact hu

end HotSpots.Barrel.PolynomialBase
