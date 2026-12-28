import HotSpots.Barrel.OuterTrace.BarrelRayAssembly
import HotSpots.Barrel.OuterTrace.BarrelNormalizedRadius

/-! The normalized radius agrees with the actual radial parameter. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel
variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

theorem normalizedRadius_rayAssembly {x : Space k} (hx : x ∈ D)
    (hr : 0 < R x) {s : ℝ} (hs : 0 ≤ s) (theta : Polar.UnitSphere p) :
    normalizedRadius R (rayAssembly D R (s, (x, theta))) = s := by
  rw [rayAssembly_apply hx]
  simp only [normalizedRadius, fiberMap_apply, baseMap_apply,
    ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.le hs), mem_sphere_zero_iff_norm.mp theta.2, mul_one]
  field_simp [hr.ne']

theorem rayAssembly_mem_domain {x : Space k} (hx : x ∈ D)
    (hr : 0 < R x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (theta : Polar.UnitSphere p) :
    rayAssembly D R (s, (x, theta)) ∈ domain p D R := by
  rw [rayAssembly_apply hx]
  simp only [domain, Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply,
    openBarrel, Set.mem_setOf_eq]
  refine ⟨hx, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hr hs.1),
    mem_sphere_zero_iff_norm.mp theta.2, mul_one]
  exact mul_lt_of_lt_one_right hr hs.2

theorem normalizedRadius_rayAssembly_ae [NeZero p] (hp : 0 < p)
    (ho : IsOpen D) (hpos : ∀ x ∈ D, 0 < R x) (w : Space k → ℝ≥0∞) :
    ∀ᵐ z ∂(beta p).prod (rayParameterMeasure p D R w),
      rayAssembly D R z ∈ domain p D R ∧
        normalizedRadius R (rayAssembly D R z) = z.1 := by
  filter_upwards [ray_ae_region ho hp w] with z hz
  exact ⟨rayAssembly_mem_domain hz.2 (hpos _ hz.2) hz.1 z.2.2,
    normalizedRadius_rayAssembly hz.2 (hpos _ hz.2) hz.1.1.le z.2.2⟩

end HotSpots.Barrel
