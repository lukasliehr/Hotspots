import HotSpots.Barrel.OuterTrace.BarrelRadialBoundaryPairing

/-! The radial Green identity for smooth tests in the actual barrel graph. -/
noncomputable section
set_option autoImplicit false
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
local notation "ν" => rayParameterMeasure p D R W.ennDensity

theorem radial_green_smooth {b : Space p → ℝ} {B : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B) (hB0 : deriv B 0 = 0)
    (hrep : ∀ w, b w = B ‖w‖)
    {f : Space (k + p) → ℝ}
    (hf : HasH1Gradient (domain p D R) f (gradient f)) (hfs : ContDiff ℝ 1 f) :
    energy V (radialGraph W ho hR hD hb) (ofHasH1Gradient V hf) =
      inner ℝ (radialBulkL2 W ho hR hD hb) (scalarMap V (ofHasH1Gradient V hf)) +
      inner ℝ (radialBoundaryL2 hp W ho hR hD hpositive hB) (Tr (ofHasH1Gradient V hf)) := by
  let hpos : ∀ x ∈ D, 0 < R x := fun x hx => hpositive x (subset_closure hx)
  let E : Space (k + p) → ℝ := fun z =>
    inner ℝ (gradient b (fiberMap k p z)) (fiberMap k p (gradient f z))
  let A : Space (k + p) → ℝ := fun z => (Δ b) (fiberMap k p z) * f z
  let Q : Space k × Polar.UnitSphere p → ℝ := fun y =>
    ((p : ℝ) * deriv B (R y.1) / R y.1) * f (rayAssembly D R (1, y))
  have hEI : Integrable E (V).measure := radialGraph_energy_integrable W ho hR hD hb hf
  have hAI : Integrable A (V).measure := radialBulk_product_integrable W ho hR hD hb hf
  have hMP := rayAssembly_preserving ho hR hp hpos W.measurable_ennDensity
  have hEP : Integrable (E ∘ rayAssembly D R) ((beta p).prod ν) :=
    hMP.integrable_comp_of_integrable hEI
  have hAP : Integrable (A ∘ rayAssembly D R) ((beta p).prod ν) :=
    hMP.integrable_comp_of_integrable hAI
  have hQ := radialBoundary_pairing hp W ho hR hD hconc hpositive hbound hB hf hfs.continuous.continuousOn
  have hQI : Integrable Q ν := hQ.2
  have hsec : (fun y => ∫ s, E (rayAssembly D R (s, y)) ∂beta p) =ᵐ[ν]
      (fun y => Q y - ∫ s, A (rayAssembly D R (s, y)) ∂beta p) := by
    filter_upwards [rayParameter_ae_base ho W.ennDensity] with y hy
    exact smooth_barrel_ray_green hp hpos hb hB hB0 hrep hfs hy
  have hi : (∫ z, E z ∂(V).measure) = (∫ y, Q y ∂ν) - ∫ z, A z ∂(V).measure := by
    calc
      _ = ∫ z, E (rayAssembly D R z) ∂(beta p).prod ν :=
        (rayAssembly_integral ho hR hp hpos W.measurable_ennDensity hEI.1).symm
      _ = ∫ y, ∫ s, E (rayAssembly D R (s, y)) ∂beta p ∂ν :=
        integral_prod_symm _ hEP
      _ = ∫ y, Q y - ∫ s, A (rayAssembly D R (s, y)) ∂beta p ∂ν :=
        integral_congr_ae hsec
      _ = (∫ y, Q y ∂ν) - ∫ y, ∫ s, A (rayAssembly D R (s, y)) ∂beta p ∂ν :=
        integral_sub hQI hAP.integral_prod_right
      _ = (∫ y, Q y ∂ν) - ∫ z, A (rayAssembly D R z) ∂(beta p).prod ν := by
        simpa only [Function.comp_def] using! congrArg (fun t : ℝ => (∫ y, Q y ∂ν) - t)
          (integral_prod_symm _ hAP).symm
      _ = _ := by
        simpa only using! congrArg (fun t : ℝ => (∫ y, Q y ∂ν) - t)
          (rayAssembly_integral ho hR hp hpos W.measurable_ennDensity hAI.1)
  rw [radialGraph_energy W ho hR hD hb hf, radialBulk_inner W ho hR hD hb hf, hQ.1]
  change (∫ z, E z ∂(V).measure) = -(∫ z, A z ∂(V).measure) + ∫ y, Q y ∂ν
  linarith

end HotSpots.Barrel
