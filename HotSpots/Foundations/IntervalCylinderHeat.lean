import HotSpots.Foundations.IntervalCylinderTrace
import HotSpots.Foundations.IntervalHeatSmoothing
import HotSpots.Foundations.CylinderMixedHeatEigen
import HotSpots.Foundations.SpectralHeatIntertwining

/-! Exact identification of interval heat with the zero-transverse cylinder heat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Interval
open WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

theorem castGraph_map_mixed :
    (mixedSpace hA W).map (castGraph (domain_eq_zeroCylinder A) W).toLinearMap =
      Cylinder.mixedSpace hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty (cylinderWeight W) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (castGraph_mem_cylinderMixed hA W u).mpr hu
  · intro hz
    refine ⟨(castGraph (domain_eq_zeroCylinder A) W).symm z, ?_,
      (castGraph (domain_eq_zeroCylinder A) W).apply_symm_apply z⟩
    apply (castGraph_mem_cylinderMixed hA W _).mp
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hz

def cylinderMixed : mixedSpace hA W ≃ₗ[ℝ]
    Cylinder.mixedSpace hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty (cylinderWeight W) :=
  (castGraph (domain_eq_zeroCylinder A) W).toLinearEquiv.ofSubmodules _ _ (castGraph_map_mixed hA W)

theorem cylinderMixed_scalar (u : mixedSpace hA W) :
    Cylinder.mixedInclusion hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty
      (cylinderWeight W) (cylinderMixed hA W u) = castScalar (domain_eq_zeroCylinder A) W (mixedInclusion hA W u) :=
  castGraph_scalar (domain_eq_zeroCylinder A) W u.val

theorem cylinderMixed_energy (u v : mixedSpace hA W) :
    Variational.energy (Cylinder.mixedInclusion hA isOpen_univ zero_transverse_bounded convex_univ
      univ_nonempty (cylinderWeight W)) (cylinderMixed hA W u) (cylinderMixed hA W v) =
      Variational.energy (mixedInclusion hA W) u v := by
  rw [Cylinder.mixed_variational_energy, mixedInclusion_energy]
  exact castGraph_energy (domain_eq_zeroCylinder A) W u.val v.val

theorem cylinderMixed_eigen {μ : ℝ} {u : mixedSpace hA W}
    (hu : Variational.IsEigenfunction (mixedInclusion hA W) μ u) :
    Variational.IsEigenfunction (Cylinder.mixedInclusion hA isOpen_univ zero_transverse_bounded
      convex_univ univ_nonempty (cylinderWeight W)) μ (cylinderMixed hA W u) := by
  constructor
  · rw [cylinderMixed_scalar]
    simpa only [map_zero] using (castScalar (domain_eq_zeroCylinder A) W).injective.ne hu.1
  · intro v
    let z := (cylinderMixed hA W).symm v
    have hv : cylinderMixed hA W z = v := (cylinderMixed hA W).apply_symm_apply v
    have hi := congrArg₂ (inner ℝ) (cylinderMixed_scalar hA W u) (cylinderMixed_scalar hA W z)
    have hi2 := (castScalar (domain_eq_zeroCylinder A) W).inner_map_map
      (mixedInclusion hA W u) (mixedInclusion hA W z)
    have hh := (cylinderMixed_energy hA W u z).trans ((hu.2 z).trans
      (congrArg (fun q : ℝ => μ * q) (hi.trans hi2)).symm)
    exact hv ▸ hh

theorem mixedHeat_zeroCylinder (t : ℝ≥0) (f : ScalarL2 W) :
    castScalar (domain_eq_zeroCylinder A) W (mixedHeat hA W t f) =
      Cylinder.mixedHeat hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty
        (cylinderWeight W) t (castScalar (domain_eq_zeroCylinder A) W f) := by
  apply Spectral.heat_intertwining (mixedSpectrum hA W).basis (mixedValue hA W)
    (mixedValue_nonneg hA W) (castScalar (domain_eq_zeroCylinder A) W).toLinearIsometry.toContinuousLinearMap
  intro i
  have h := Cylinder.mixedHeat_eigenfunction hA isOpen_univ zero_transverse_bounded convex_univ
    univ_nonempty (cylinderWeight W) t (cylinderMixed_eigen hA W (mixedVector_eigen hA W i))
  have hv : mixedInclusion hA W (mixedVector hA W i) = (mixedSpectrum hA W).basis i :=
    Variational.formVector_scalar (V := mixedSpace hA W) (H := ScalarL2 W) _ _ i
  simpa only [cylinderMixed_scalar, hv, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] using h

end HotSpots.Interval
