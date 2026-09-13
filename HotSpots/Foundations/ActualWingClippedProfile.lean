import HotSpots.Foundations.WingClippedCoreProfile

/-! The actual oriented finite eigenfunction family realizes the clipped profile data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeakTransport WeightedSobolev
variable {n : ℕ} {c m Q : ℝ≥0} (hn : 0 < n) (hm : 0 < (m : ℝ))
  [CompactSpace (closure (domain n m))]

theorem actual_fixed_core_clipped_profile
    (hlarge : 4 * (c : ℝ) * (2 * Real.sqrt n) ^ 2 ≤ (m : ℝ) ^ 2)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum (c : ℝ) y ≤ (m : ℝ) ^ 2)
    {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z) (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight c.coe_nonneg hm hM hn hE ell))
    (hO : OrientedLimit c.coe_nonneg hm hM hn hE he V u F)
    {lambda0 : ℝ}
    (hLambda : Tendsto (firstValue c.coe_nonneg hm hM hn hE) atTop (𝓝 lambda0))
    {core0 : Space (n + 1) → ℝ}
    (hcont0 : ContinuousOn core0 (closure (CorePotential.core n)))
    (hrep0 : scalarMap V u =ᵐ[V.measure] core0)
    (hq : LipschitzOnWith Q
      (fun y => core0 (point n (4, y)) /
        maxOn (closure (CorePotential.core n)) (fun x => |core0 x|))
      (closedBall (0 : Space n) (2 * Real.sqrt n))) :
    ∃ phi : Space (n + 1) → ℝ,
      ClippedCoreProfile m c Q
        (fun x => core0 x / maxOn (closure (CorePotential.core n)) (fun z => |core0 z|)) phi := by
  obtain ⟨f, phi, L, hM0, hLip, hp, hlim, hdata, happrox, _⟩ :=
    actual_fixed_core_wing_profile hn hm hlarge hM hE he hV F hO hLambda hcont0 hrep0 hq
  refine ⟨phi, ClippedCoreProfile.of_uniform_profile hn hm hLip hp hlim ?_ happrox⟩
  filter_upwards [hdata] with ell hell
  exact ⟨hell.2.2.1, hell.2.1⟩

end HotSpots.Wing
