import HotSpots.Core.Normalization.CoreNormalizationUniformFiber
import HotSpots.Core.Normalization.CoreProductSurvivalHeat

/-! The actual continuous fiber error is the transverse datum dominating the normalized core. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreCold
variable {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
  (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
  {L : ℝ≥0} (hL : LipschitzOnWith L u.value
    (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))))

include hL

theorem fiberError_closure_lipschitz :
    LipschitzOnWith L (fiberError hD hψ hb β hn u) (closure (GaussianBall.ouDomain n)) := by
  simpa only [GaussianBall.ouDomain, GaussianBall.radius, closure_ball (0 : Space n) (ProductGaussian.core_radius_pos hn).ne'] using
    fiberError_lipschitz hD hψ hb β hn u hL

def fiberClosure : C(closure (GaussianBall.ouDomain n), ℝ) :=
  closureOfRepresentative (fiberError hD hψ hb β hn u) (fiberError_closure_lipschitz hD hψ hb β hn u hL).continuousOn

theorem fiberClosure_lipschitz : LipschitzWith L (fiberClosure hD hψ hb β hn u hL) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (fiberError_closure_lipschitz hD hψ hb β hn u hL).dist_le_mul x x.property y y.property

theorem fiberClosure_nonneg : ∀ y, 0 ≤ fiberClosure hD hψ hb β hn u hL y := by
  intro y
  apply (fiberError_bounds hD hψ hb β hn u _).1
  have hy := y.property
  simpa only [GaussianBall.ouDomain, GaussianBall.radius, closure_ball (0 : Space n) (ProductGaussian.core_radius_pos hn).ne'] using hy

def fiberL2 : ScalarL2 (GaussianBall.ouWeight hn) :=
  (fiberError_memLp hD hψ hb β hn u hL).toLp (fiberError hD hψ hb β hn u)

theorem fiberL2_ae : fiberL2 hD hψ hb β hn u hL =ᵐ[(GaussianBall.ouWeight hn).measure] fiberError hD hψ hb β hn u :=
  (fiberError_memLp hD hψ hb β hn u hL).coeFn_toLp

theorem fiberClosure_input :
    letI : CompactSpace (closure (GaussianBall.ouDomain n)) :=
      isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain n)) :=
      ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
    closureInput (GaussianBall.ouWeight hn) (GaussianBall.ouDomain_open n) (GaussianBall.ouDomain_bounded n)
      (fiberClosure hD hψ hb β hn u hL) = fiberL2 hD hψ hb β hn u hL := by
  letI : CompactSpace (closure (GaussianBall.ouDomain n)) :=
    isCompact_iff_compactSpace.mp (GaussianBall.ouDomain_bounded n).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (GaussianBall.ouDomain n)) :=
    ⟨by simpa using (GaussianBall.ouDomain_bounded n).measure_lt_top (μ := volume)⟩
  exact closureOfRepresentative_input (GaussianBall.ouWeight hn) (GaussianBall.ouDomain_open n)
    (GaussianBall.ouDomain_bounded n) (fiberError_closure_lipschitz hD hψ hb β hn u hL).continuousOn
    (fiberL2 hD hψ hb β hn u hL) (fiberL2_ae hD hψ hb β hn u hL)

omit hL in
theorem value_le_profile_add_fiber {z : Space (n + 1)}
    (hz : z ∈ closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) :
    u.value z ≤ coefficient hD hψ hb β hn u * CoreMixed.profile IntervalBaseline.length_pos (D / n) (axial n z) +
      fiberError hD hψ hb β hn u (transverse n z) := by
  have hsub : domain 4 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆
      (transverse n) ⁻¹' closure (ball (0 : Space n) (2 * Real.sqrt n)) :=
    fun x hx => subset_closure hx.2
  have hy : transverse n z ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)) :=
    closure_minimal hsub (isClosed_closure.preimage (transverse n).continuous) hz
  have hh := le_fiberSup IntervalBaseline.length_pos (error_continuous hD hψ hb β hn u) hy (closure_axial_mem hz)
  have he : Cylinder.point n (axial n z, transverse n z) = z := Cylinder.point_coordinate n z
  rw [he] at hh
  have hl := (le_abs_self (error hD hψ hb β hn u z)).trans hh
  exact sub_le_iff_le_add'.mp hl

def fiberLift : ScalarL2 (coreWeight hD hψ hb β n) :=
  (referenceWeight D hn).changeL2 (coreWeight hD hψ hb β n)
    (CoreProduct.transverseDatum IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
      (fiberL2 hD hψ hb β hn u hL))

theorem fiberLift_ae : fiberLift hD hψ hb β hn u hL =ᵐ[(coreWeight hD hψ hb β n).measure]
    (fun z => fiberError hD hψ hb β hn u (transverse n z)) := by
  let W := coreWeight hD hψ hb β n
  let V := referenceWeight D hn
  let WI := ProductCylinderWeight.intervalWeight IntervalBaseline.length_pos 2 (D / n)
  let WB := GaussianBall.ouWeight hn
  letI : IsProbabilityMeasure WB.measure :=
    GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)
  have hdata := CoreProduct.transverseDatum_ae IntervalBaseline.length_pos (D / n) hn
    (ProductGaussian.core_radius_pos hn) (fiberL2 hD hψ hb β hn u hL)
  have hF := (ProductCylinderWeight.transverse_weighted WI WB).quasiMeasurePreserving.ae_eq
    (fiberL2_ae hD hψ hb β hn u hL)
  apply (V.changeL2_ae W _).trans
  apply W.ae_iff.mpr
  apply V.ae_iff.mp
  exact hdata.trans hF

theorem scalar_le_profile_add_fiber :
    ∀ᵐ z ∂(coreWeight hD hψ hb β n).measure,
      scalarMap (coreWeight hD hψ hb β n) u.pair.val z ≤
        coefficient hD hψ hb β hn u * scalarMap (coreWeight hD hψ hb β n)
          (CoreMixed.test IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
            (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (coreWeight hD hψ hb β n) (D / n)).val z +
          fiberLift hD hψ hb β hn u hL z := by
  let W := coreWeight hD hψ hb β n
  filter_upwards [u.representative,
    CoreMixed.test_scalar IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W (D / n),
    fiberLift_ae hD hψ hb β hn u hL,
    W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hu hp hg hz
  rw [hu, hp, hg]
  exact value_le_profile_add_fiber hD hψ hb β hn u (subset_closure hz)

end HotSpots.CoreNormalization
