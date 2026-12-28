import HotSpots.Barrel.OuterTrace.BarrelSmoothRays
import HotSpots.Barrel.Geometry.BarrelClosure

/-! Physical ray endpoints lie on the barrel boundary. Compact interior
sets are avoided on a final interval of each ray. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology

namespace HotSpots.Barrel

variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

theorem rayAssembly_coordinates (s : ℝ) (y : Space k × Polar.UnitSphere p) :
    coordinates k p (rayAssembly D R (s, y)) =
      (y.1, (interiorRadius D R y.1 * s) • (y.2 : Space p)) :=
  (coordinates k p).apply_symm_apply _

theorem ray_endpoint_not_mem_domain (hpos : ∀ x ∈ D, 0 < R x)
    {y : Space k × Polar.UnitSphere p} (hy : y.1 ∈ D) :
    rayAssembly D R (1, y) ∉ domain p D R := by
  change ¬ ((coordinates k p (rayAssembly D R (1, y))).1 ∈ D ∧
    ‖(coordinates k p (rayAssembly D R (1, y))).2‖ < R (coordinates k p (rayAssembly D R (1, y))).1)
  rw [rayAssembly_coordinates]
  simp only [interiorRadius_eq hy, mul_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hpos _ hy), mem_sphere_zero_iff_norm.mp y.2.2, mul_one, lt_self_iff_false,
    and_false, not_false_eq_true]

theorem ray_mem_closure (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) {y : Space k × Polar.UnitSphere p} (hy : y.1 ∈ D)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rayAssembly D R (s, y) ∈ closure (domain p D R) := by
  change rayAssembly D R (s, y) ∈
    closure ((coordinates k p).toHomeomorph ⁻¹' openBarrel D R)
  rw [← (coordinates k p).toHomeomorph.preimage_closure (openBarrel D R),
    openBarrel_closure hR hpos]
  change (coordinates k p (rayAssembly D R (s, y))).1 ∈ closure D ∧
    ‖(coordinates k p (rayAssembly D R (s, y))).2‖ ≤ R (coordinates k p (rayAssembly D R (s, y))).1
  rw [rayAssembly_coordinates]
  refine ⟨subset_closure hy, ?_⟩
  rw [interiorRadius_eq hy, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hpos _ (subset_closure hy)).le hs.1),
    mem_sphere_zero_iff_norm.mp y.2.2, mul_one]
  exact mul_le_of_le_one_right (hpos _ (subset_closure hy)).le hs.2

theorem ray_final_interval_avoids_compact (hpos : ∀ x ∈ D, 0 < R x)
    {L : Set (Space (k + p))} (hL : IsCompact L) (hLK : L ⊆ domain p D R)
    {y : Space k × Polar.UnitSphere p} (hy : y.1 ∈ D) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc a 1, rayAssembly D R (s, y) ∉ L := by
  have hn : rayAssembly D R (1, y) ∈ Lᶜ :=
    fun h => ray_endpoint_not_mem_domain hpos hy (hLK h)
  have ht : ∀ᶠ s in 𝓝 (1 : ℝ), rayAssembly D R (s, y) ∈ Lᶜ :=
    ((rayAssembly_contDiff y 1).continuous.tendsto 1).eventually
      (hL.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp ht
  let a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨a, ⟨ha0, ha1⟩, ?_⟩
  intro s hs
  apply hnear
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
  have hal : 1 - δ / 2 ≤ a := le_max_right _ _
  linarith [hs.1]

end HotSpots.Barrel
