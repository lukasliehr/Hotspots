import HotSpots.Barrel.Angular.BarrelCoordinateHilbert
import HotSpots.Barrel.Angular.BarrelPolarAssembly

/-! Spherical sampling is globally nonexpanding, including the fiber axis. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric

namespace HotSpots.Barrel

def sphericalSample {k p : ℕ} (ω : Polar.UnitSphere p) (z : Space (k + p)) : Space (k + p) :=
  (coordinates k p).symm (baseMap k p z, ‖fiberMap k p z‖ • (ω : Space p))

theorem sphericalSample_coordinates {k p : ℕ} (ω : Polar.UnitSphere p) (z : Space (k + p)) :
    coordinates k p (sphericalSample ω z) = (baseMap k p z, ‖fiberMap k p z‖ • (ω : Space p)) :=
  (coordinates k p).apply_symm_apply _

theorem sphericalSample_assembly {k p : ℕ} (ω : Polar.UnitSphere p)
    (z : (Space k × Polar.PositiveRadius) × Polar.UnitSphere p) :
    sphericalSample ω (angularAssembly k p z) = angularAssembly k p (z.1, ω) := by
  unfold sphericalSample
  rw [baseMap_apply, fiberMap_apply, angularAssembly_radius, angularAssembly_coordinates]
  rfl

theorem sphericalSample_lipschitz {k p : ℕ} (ω : Polar.UnitSphere p) :
    LipschitzWith 1 (sphericalSample (k := k) ω) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have hω : ‖(ω : Space p)‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using ω.2
  have he : coordinates k p (sphericalSample ω x - sphericalSample ω y) =
      (baseMap k p x - baseMap k p y, (‖fiberMap k p x‖ - ‖fiberMap k p y‖) • (ω : Space p)) := by
    rw [map_sub, sphericalSample_coordinates, sphericalSample_coordinates]
    apply Prod.ext
    · rfl
    · exact (sub_smul _ _ _).symm
  have hs := coordinates_norm_square k p (sphericalSample ω x - sphericalSample ω y)
  rw [he] at hs
  simp only [norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs] at hs
  have hxy := coordinates_norm_square k p (x - y)
  change ‖x - y‖ ^ 2 = ‖baseMap k p (x - y)‖ ^ 2 + ‖fiberMap k p (x - y)‖ ^ 2 at hxy
  rw [map_sub, map_sub] at hxy
  have hn := abs_norm_sub_norm_le (fiberMap k p x) (fiberMap k p y)
  have hn' := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hn
  rw [sq_abs] at hn'
  nlinarith [norm_nonneg (sphericalSample ω x - sphericalSample ω y), norm_nonneg (x - y)]

theorem sphericalSample_continuous {k p : ℕ} (ω : Polar.UnitSphere p) :
    Continuous (sphericalSample (k := k) ω) := (sphericalSample_lipschitz ω).continuous

end HotSpots.Barrel
