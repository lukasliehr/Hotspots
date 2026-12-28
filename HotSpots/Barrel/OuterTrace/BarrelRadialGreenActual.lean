import HotSpots.Barrel.OuterTrace.BarrelRadialGreenSmooth

/-! The radial Green identity for every actual weak graph function, obtained
by the constructed convex smooth density and bounded outer trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

local notation "V" => W.onBarrel p ho hR
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound

theorem radial_green {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) (hB0 : deriv B 0 = 0)
    (hrep : ∀ w, b w = B ‖w‖) (v : graph V) :
    energy V (radialGraph W ho hR hD hb) v =
      inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V v) +
      inner ℝ (radialBoundaryL2 hp W ho hR hD hpositive hB) (Tr v) := by
  have hE : Continuous (fun v : graph V => energy V (radialGraph W ho hR hD hb) v) := by
    change Continuous (fun v : graph V => inner ℝ
      (gradientMap V (radialGraph W ho hR hD hb)) (gradientMap V v))
    exact continuous_const.inner (gradientMap V).continuous
  have hI : Continuous (fun v : graph V =>
      inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V v) +
      inner ℝ (radialBoundaryL2 hp W ho hR hD hpositive hB) (Tr v)) :=
    (continuous_const.inner (scalarMap V).continuous).add
      (continuous_const.inner (Tr).continuous)
  obtain ⟨f, hf, hs, ht⟩ := barrel_smoothGraphDensity W ho hR hD hconc hpositive v
  apply (isClosed_eq hE hI).mem_of_tendsto ht
  exact Eventually.of_forall fun n =>
    radial_green_smooth hp W ho hR hD hconc hpositive hbound hb hB hB0 hrep
      (hf n) ((hs n).1.of_le (by simp))

theorem radial_green_zero_trace {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) (hB0 : deriv B 0 = 0)
    (hrep : ∀ w, b w = B ‖w‖) (v : graph V) (hv : Tr v = 0) :
    energy V (radialGraph W ho hR hD hb) v =
      inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V v) := by
  rw [radial_green hp W ho hR hD hconc hpositive hbound hb hB hB0 hrep v,
    hv, inner_zero_right, add_zero]

theorem ambient_radial_green {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    (hr : AmbientRadial b) (u : Polar.UnitSphere p) (v : graph V) :
    energy V (radialGraph W ho hR hD hb) v =
      inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V v) +
      inner ℝ (radialBoundaryL2 hp W ho hR hD hpositive
        (canonicalRadialProfile_contDiff hb u)) (Tr v) :=
  radial_green hp W ho hR hD hconc hpositive hbound hb
    (canonicalRadialProfile_contDiff hb u) (canonicalRadialProfile_deriv_zero hb hr u)
    (canonicalRadialProfile_rep hr u) v


theorem radial_green_original_profile {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hrep : ∀ w, b w = B ‖w‖) (v : graph V) :
    energy V (radialGraph W ho hR hD hb) v =
      (∫ z, -(Δ b) (fiberMap k p z) * scalarMap V v z ∂(V).measure) +
      (∫ y, ((p : ℝ) * deriv B (R y.1) / R y.1) * Tr v y
        ∂rayParameterMeasure p D R W.ennDensity) := by
  let u : Polar.UnitSphere p :=
    ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by
      rw [mem_sphere_zero_iff_norm]
      simp⟩
  have hr : AmbientRadial b := by
    intro w z he
    rw [hrep w, hrep z, he]
  have hg := ambient_radial_green hp W ho hR hD hconc hpositive hbound hb hr u v
  rw [hg]
  congr 1
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [radialBulkL2_ae W ho hR hD hb] with z hz
    rw [hz]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [radialBoundaryL2_ae hp W ho hR hD hpositive
      (canonicalRadialProfile_contDiff hb u),
      rayParameter_ae_base ho W.ennDensity] with y hy hyD
    rw [hy, ← canonicalRadialProfile_deriv_eq hrep u (hpositive y.1 (subset_closure hyD))]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

theorem radial_green_original_weak_pair {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hrep : ∀ w, b w = B ‖w‖)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain p D R) f G) :
    energy V (radialGraph W ho hR hD hb) (ofHasH1Gradient V hf) =
      (∫ z, -(Δ b) (fiberMap k p z) * f z ∂(V).measure) +
      (∫ y, ((p : ℝ) * deriv B (R y.1) / R y.1) *
        Tr (ofHasH1Gradient V hf) y ∂rayParameterMeasure p D R W.ennDensity) := by
  rw [radial_green_original_profile hp W ho hR hD hconc hpositive hbound hb hrep]
  congr 1
  exact integral_congr_ae (EventuallyEq.rfl.mul (scalar_ofHasH1Gradient V hf))


theorem ambient_radial_green_zero_trace {b : Space p → ℝ} (hb : ContDiff ℝ 2 b)
    (hr : AmbientRadial b) (v : graph V) (hv : Tr v = 0) :
    energy V (radialGraph W ho hR hD hb) v =
      inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V v) := by
  let u : Polar.UnitSphere p := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by
    rw [mem_sphere_zero_iff_norm]; simp⟩
  rw [ambient_radial_green hp W ho hR hD hconc hpositive hbound hb hr u v,
    hv, inner_zero_right, add_zero]

end HotSpots.Barrel
