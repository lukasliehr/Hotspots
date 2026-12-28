import HotSpots.Barrel.OuterTrace.AmbientRadialCalculus
import HotSpots.Barrel.OuterTrace.BarrelOuterTrace

/-! Actual graph and L2 coefficient data for the radial Green identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped ENNReal NNReal Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

def fiberFunction {k p : ℕ} (b : Space p → ℝ) (z : Space (k + p)) : ℝ :=
  b (fiberMap k p z)

theorem fiberFunction_contDiff {k p : ℕ} {b : Space p → ℝ} {n : ℕ∞ω}
    (hb : ContDiff ℝ n b) : ContDiff ℝ n (fiberFunction (k := k) b) :=
  hb.comp (fiberMap k p).contDiff

theorem fiberFunction_gradient {k p : ℕ} {b : Space p → ℝ}
    (hb : Differentiable ℝ b) (z : Space (k + p)) :
    gradient (fiberFunction (k := k) b) z =
      fiberInclusion k p (gradient b (fiberMap k p z)) := by
  have h := (hb (fiberMap k p z)).hasFDerivAt.comp z (fiberMap k p).hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, fiberInclusion_inner, inner_gradient_left]
  exact congrArg (fun L : Space (k + p) →L[ℝ] ℝ => L v) h.fderiv

theorem ambient_laplacian_continuous {p : ℕ} {b : Space p → ℝ}
    (hb : ContDiff ℝ 2 b) : Continuous (Δ b) := by
  have hg : ContDiff ℝ 1 (gradient b) :=
    (InnerProductSpace.toDual ℝ (Space p)).symm.contDiff.comp
      (hb.fderiv_right (by norm_num))
  have he : (Δ b) = coordinateDivergence (gradient b) :=
    funext fun x => (coordinateDivergence_gradient hb x).symm
  rw [he]
  exact coordinateDivergence_continuous hg

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]

local notation "V" => W.onBarrel p ho hR
local notation "oK" => domain_open p ho hR
local notation "bK" => domain_bounded p (And.left (And.right (And.right hD))) hR

def radialGraph {b : Space p → ℝ} (hb : ContDiff ℝ 2 b) : graph V :=
  ofHasH1Gradient V (bounded_contDiff_hasH1Gradient oK bK
    ((fiberFunction_contDiff hb).of_le (by norm_num)))

theorem radialGraph_scalar {b : Space p → ℝ} (hb : ContDiff ℝ 2 b) :
    scalarMap V (radialGraph W ho hR hD hb) =ᵐ[(V).measure] fiberFunction b :=
  scalar_ofHasH1Gradient V _

theorem radialGraph_gradient {b : Space p → ℝ} (hb : ContDiff ℝ 2 b) :
    gradientMap V (radialGraph W ho hR hD hb) =ᵐ[(V).measure]
      (fun z => fiberInclusion k p (gradient b (fiberMap k p z))) := by
  exact (gradient_ofHasH1Gradient V _).trans
    (Eventually.of_forall (fiberFunction_gradient (hb.differentiable (by norm_num))))

include hD in
theorem radialBulk_memLp {b : Space p → ℝ} (hb : ContDiff ℝ 2 b) :
    MemLp (fun z : Space (k + p) => -(Δ b) (fiberMap k p z)) 2 (V).measure :=
  (V).memLp_iff.mpr (bounded_continuous_memLp oK bK
    (((ambient_laplacian_continuous hb).comp (fiberMap k p).continuous).neg.continuousOn))

set_option maxHeartbeats 800000 in
def radialBulkL2 {b : Space p → ℝ} (hb : ContDiff ℝ 2 b) : ScalarL2 V := by
  have hmem : MemLp (fun z : Space (k + p) => -(Δ b) (fiberMap k p z))
      2 (W.onBarrel p ho hR).measure :=
    radialBulk_memLp (k := k) (p := p) (b := b) W ho hR hD hb
  exact hmem.toLp (fun z : Space (k + p) => -(Δ b) (fiberMap k p z))

theorem radialBulkL2_ae {b : Space p → ℝ} (hb : ContDiff ℝ 2 b) :
    radialBulkL2 W ho hR hD hb =ᵐ[(V).measure]
      (fun z => -(Δ b) (fiberMap k p z)) :=
  (radialBulk_memLp W ho hR hD hb).coeFn_toLp

def radialBoundaryCoefficient (B : ℝ → ℝ) (y : Space k × Polar.UnitSphere p) : ℝ :=
  (p : ℝ) * deriv B (interiorRadius D R y.1) / interiorRadius D R y.1

include ho hR in
theorem radialBoundaryCoefficient_measurable {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) :
    Measurable (radialBoundaryCoefficient (p := p) (D := D) (R := R) B) :=
  (measurable_const.mul ((hB.continuous_deriv (by norm_num)).measurable.comp
    ((interiorRadius_measurable ho hR).comp measurable_fst))).div
      ((interiorRadius_measurable ho hR).comp measurable_fst)

include hp ho hR hD hpositive in
theorem radialBoundaryCoefficient_memLp {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) :
    MemLp (radialBoundaryCoefficient (p := p) (D := D) (R := R) B) 2
      (rayParameterMeasure p D R W.ennDensity) := by
  letI := rayParameter_isProbability ho hR hp
    (fun x hx => hpositive x (subset_closure hx)) W.measurable_ennDensity
  have hc : ContinuousOn (fun x => (p : ℝ) * deriv B (R x) / R x) (closure D) :=
    (continuousOn_const.mul
      ((hB.continuous_deriv (by norm_num)).comp_continuousOn hR)).div hR
        (fun x hx => (hpositive x hx).ne')
  obtain ⟨M, hM⟩ := hD.2.2.1.isCompact_closure.exists_bound_of_continuousOn hc
  apply MemLp.of_bound (radialBoundaryCoefficient_measurable ho hR hB).aestronglyMeasurable M
  filter_upwards [rayParameter_ae_base ho W.ennDensity] with y hy
  simpa only [radialBoundaryCoefficient, interiorRadius_eq hy] using hM y.1 (subset_closure hy)

def radialBoundaryL2 {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) :
    Lp ℝ 2 (rayParameterMeasure p D R W.ennDensity) :=
  (radialBoundaryCoefficient_memLp hp W ho hR hD hpositive hB).toLp
    (radialBoundaryCoefficient (p := p) (D := D) (R := R) B)

theorem radialBoundaryL2_ae {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) :
    radialBoundaryL2 hp W ho hR hD hpositive hB =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => (p : ℝ) * deriv B (R y.1) / R y.1) := by
  filter_upwards [(radialBoundaryCoefficient_memLp hp W ho hR hD hpositive hB).coeFn_toLp,
    rayParameter_ae_base ho W.ennDensity] with y hy hyD
  simpa only [radialBoundaryCoefficient, interiorRadius_eq hyD] using! hy

end HotSpots.Barrel
