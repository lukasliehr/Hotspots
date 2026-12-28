import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialGeometry
import HotSpots.Barrel.OuterTrace.BarrelOuterTrace

/-! Closure radius bounds and the actual normalized outer trace on the
selected polynomial barrels, supplying the geometry of the heat residual. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev
variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} (hT : 0 < T) (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))

include hT hp in
theorem radius_closure_lipschitz :
    LipschitzOnWith (⟨Real.sqrt (2*T/p),Real.sqrt_nonneg _⟩ * B.L)
      (radius p T B.potential) (closure D) :=
  radius_lipschitzOn (LipschitzOnWith.closure B.continuous B.lipschitz) hp hT.le

include hT hp hMp in
theorem radius_closure_lower :
    ∀ x ∈ closure D, Real.sqrt (2*T*p)/2 ≤ radius p T B.potential x := by
  intro x hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv := (B.bounds x hx).2
  have hh : B.potential x / (p : ℝ) < 1/2 := (div_lt_iff₀ hp').mpr (by linarith)
  have hs := Real.sqrt_nonneg (2*T*p)
  dsimp only [radius]
  nlinarith

def heatOuterTrace [NeZero p] : graph (B.barrelWeight hT p hp hMp) →L[ℝ]
    Lp ℝ 2 (rayParameterMeasure p D (radius p T B.potential) (B.barrelDensity hT p hp hMp).ennDensity) := by
  letI : IsProbabilityMeasure (weightedVolume p D (radius p T B.potential)
      (B.barrelDensity hT p hp hMp).ennDensity) := B.barrel_probability hT p hp hMp
  exact outerTrace hp (B.barrelDensity hT p hp hMp) B.domain.2.1
    (radius_continuousOn p T B.continuous) B.domain (radius_concave B.convex p T)
    (B.radius_positive hT p hp hMp) (C := ⟨Real.sqrt (2*T*p),Real.sqrt_nonneg _⟩)
    (fun x hx => radius_le_scale p T (B.bounds x (subset_closure hx)).1)

end HotSpots.Barrel.PolynomialBase
