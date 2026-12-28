import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialBase
import HotSpots.Barrel.RadialSpectrum.BarrelUniformWeight

/-! Actual unweighted polynomial barrels and their normalized first spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} (hT : 0 < T) (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))

include hT hp hMp

theorem radius_positive : ∀ x ∈ closure D, 0 < radius p T B.potential x :=
  fun x hx => radius_pos hp hT B.M_nonneg hMp (B.bounds x hx).2

theorem barrel_domain : IsBoundedConvexDomain (Barrel.domain p D (radius p T B.potential)) :=
  domain_isBoundedConvexDomain p B.domain (radius_continuousOn p T B.continuous)
    (radius_concave B.convex p T) (B.radius_positive hT p hp hMp)

def barrelDensity : BaseWeight D := (BaseWeight.one D).normalized p B.domain.2.1
  (radius_continuousOn p T B.continuous) B.domain.2.2.1 (B.barrel_domain hT p hp hMp).1

def barrelWeight : Weight (Barrel.domain p D (radius p T B.potential)) :=
  (B.barrelDensity hT p hp hMp).onBarrel p B.domain.2.1 (radius_continuousOn p T B.continuous)

theorem barrelWeight_measure : (B.barrelWeight hT p hp hMp).measure =
    uniformProbability p D (radius p T B.potential) :=
  BaseWeight.normalized_one_measure p B.domain.2.1 _ B.domain.2.2.1 _

instance barrel_probability : IsProbabilityMeasure (B.barrelWeight hT p hp hMp).measure :=
  BaseWeight.normalized_isProbability _ _ _ _ _ _

theorem barrel_smooth : SmoothGraphDensity (B.barrelWeight hT p hp hMp) :=
  smoothGraphDensity_convex _ (B.barrel_domain hT p hp hMp).2.1
    (B.barrel_domain hT p hp hMp).2.2.1 (B.barrel_domain hT p hp hMp).2.2.2
    (B.barrel_domain hT p hp hMp).1

theorem barrel_marginal : MeasurePreserving (baseMap k p)
    (B.barrelWeight hT p hp hMp).measure (B.polynomial p hp hMp).measure := by
  refine ⟨(baseMap k p).measurable, ?_⟩
  rw [B.barrelWeight_measure, B.polynomial_measure]
  exact uniform_radius_marginal B.domain.2.1 B.domain.2.2.1 B.domain.1 B.continuous B.bounds hp hMp hT

theorem barrel_profile : profileBaseProbability p D (radius p T B.potential)
    (B.barrelDensity hT p hp hMp).ennDensity = (B.polynomial p hp hMp).measure := by
  letI : NeZero p := ⟨hp.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume p D (radius p T B.potential)
      (B.barrelDensity hT p hp hMp).ennDensity) := B.barrel_probability hT p hp hMp
  have h := profileBase_preserving hp B.domain.2.1 (radius_continuousOn p T B.continuous)
    (fun x hx => B.radius_positive hT p hp hMp x (subset_closure hx))
    (B.barrelDensity hT p hp hMp).measurable_ennDensity
  exact h.map_eq.symm.trans (B.barrel_marginal hT p hp hMp).map_eq

theorem radius_lower : ∀ x ∈ D, Real.sqrt (2 * T * p) / 2 ≤ radius p T B.potential x := by
  intro x hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv := (B.bounds x (subset_closure hx)).2
  have hh : B.potential x / (p : ℝ) < 1 / 2 := (div_lt_iff₀ hp').mpr (by linarith)
  have hs := Real.sqrt_nonneg (2 * T * p)
  dsimp only [radius]
  nlinarith

def barrelSpectrum : CompactSpectrum.OrderedData
    (Variational.resolvent (scalarMap (B.barrelWeight hT p hp hMp))) :=
  convexSpectrum _ (by omega : 0 < k + p) (B.barrel_domain hT p hp hMp).2.1
    (B.barrel_domain hT p hp hMp).2.2.1 (B.barrel_domain hT p hp hMp).2.2.2
    (B.barrel_domain hT p hp hMp).1

def barrelValue : ℝ := Variational.formValue (scalarMap (B.barrelWeight hT p hp hMp))
  (B.barrelSpectrum hT p hp hMp) 1

theorem barrelValue_pos : 0 < B.barrelValue hT p hp hMp :=
  convexSpectrum_first_positive _ _ _ _ _ _

theorem barrelSpectrum_zero : Variational.formValue (scalarMap (B.barrelWeight hT p hp hMp))
    (B.barrelSpectrum hT p hp hMp) 0 = 0 := convexSpectrum_zero _ _ _ _ _ _

theorem barrel_unit_exists : ∃ u : graph (B.barrelWeight hT p hp hMp),
    IsFormEigenfunction (B.barrelWeight hT p hp hMp) (B.barrelValue hT p hp hMp) u ∧
      ‖scalarMap (B.barrelWeight hT p hp hMp) u‖ = 1 := by
  let W := B.barrelWeight hT p hp hMp
  let s := B.barrelSpectrum hT p hp hMp
  refine ⟨Variational.formVector (scalarMap W) s 1, Variational.formVector_eigen _ _ _, ?_⟩
  rw [Variational.formVector_scalar]
  exact s.basis.orthonormal.norm_eq_one 1

end HotSpots.Barrel.PolynomialBase
