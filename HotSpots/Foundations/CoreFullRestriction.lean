import HotSpots.Foundations.CylinderMixedScalingEigen
import HotSpots.Foundations.CylinderParityEigenRestriction
import HotSpots.Foundations.CoreNormalizedBounds
import HotSpots.Foundations.CoreParitySpectrum

/-! The actual full odd core restricts to the original half-core weak eigenproblem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff
namespace HotSpots.Cylinder
open WeightedSobolev

theorem weightedRestrictPositive_scalar_ae {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (V : Weight (domain A B)) (W : Weight (slab (-A) A B)) (u : graph W) :
    scalarMap V (weightedRestrictPositive hA V W u) =ᵐ[V.measure] scalarMap W u := by
  have hsub : domain A B ⊆ slab (-A) A B :=
    slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl
  have hb := (W.ae_iff.mp (scalar_toBaseGraph_ae W u)).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  exact (scalar_fromBaseGraph_ae V (restrictPositive hA (toBaseGraph W u))).trans
    (V.ae_iff.mpr ((restrictPositive_scalar hA (toBaseGraph W u)).trans hb))

end HotSpots.Cylinder
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev

theorem full_core_restriction {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n)
    (u : graph (CoreParity.probability hD hψ hb β hn))
    (hu : IsFormEigenfunction (CoreParity.probability hD hψ hb β hn)
      (CoreMixed.coreValue hD.le hψ hb β n) u)
    (hodd : weightedGraphReflection (CoreParity.probability hD hψ hb β hn)
      (CoreParity.probability_symmetry hD hψ hb β hn) u = -u) :
    ∃ v : coreSpace hD.le hψ hb β hn,
      (∀ w : coreSpace hD.le hψ hb β hn,
        energy (coreWeight hD.le hψ hb β n) v.val w.val =
          CoreMixed.coreValue hD.le hψ hb β n * inner ℝ
            (scalarMap (coreWeight hD.le hψ hb β n) v.val)
            (scalarMap (coreWeight hD.le hψ hb β n) w.val)) ∧
      scalarMap (coreWeight hD.le hψ hb β n) v.val =ᵐ[
        volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))]
          scalarMap (CoreParity.probability hD hψ hb β hn) u := by
  let WF := CoreParity.fullWeight hD hψ hb β n
  let U := CoreParity.probability hD hψ hb β hn
  let V := positiveWeight IntervalBaseline.length_pos WF
  let N := V.normalize (CoreParity.half_volume_ne_zero hn)
  let W := coreWeight hD.le hψ hb β n
  have hnB : (ball (0 : Space n) (2 * Real.sqrt n)).Nonempty :=
    nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)
  let uodd : weightedOddFullSpace U := ⟨u,
    (mem_weightedOddFullSpace U (CoreParity.probability_symmetry hD hψ hb β hn) isOpen_ball u).mpr hodd⟩
  let vN := (weightedOddExtensionEquiv U isOpen_ball IntervalBaseline.length_pos
    isBounded_ball (convex_ball _ _) hnB N).symm uodd
  have hvN := normalizedOddRestriction_eigen IntervalBaseline.length_pos isOpen_ball
    isBounded_ball (convex_ball _ _) hnB WF (CoreParity.fullWeight_symmetry hD hψ hb β n)
    (CoreParity.full_volume_ne_zero hn) (CoreParity.half_volume_ne_zero hn) uodd hu
  let vV := changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) hnB N V vN
  have heN : changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball
      (convex_ball _ _) hnB V N vV = vN := by
    apply Subtype.ext
    exact changeWeight_inverse N V vN.val
  have hvV : Variational.IsEigenfunction
      (mixedInclusion IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _) hnB V)
      (CoreMixed.coreValue hD.le hψ hb β n) vV := by
    apply (changeMixedWeight_scale_eigen_iff IntervalBaseline.length_pos isOpen_ball
      isBounded_ball (convex_ball _ _) hnB V _ _ vV).mp
    change Variational.IsEigenfunction
      (mixedInclusion IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _) hnB N)
      (CoreMixed.coreValue hD.le hψ hb β n)
      (changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _) hnB V N vV)
    rw [heN]
    exact hvN
  let v := changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) hnB V W vV
  have hweak : ∀ w : mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _) hnB V, energy V vV.val w.val =
      CoreMixed.coreValue hD.le hψ hb β n * inner ℝ (scalarMap V vV.val) (scalarMap V w.val) := by
    intro w
    exact (mixed_variational_energy IntervalBaseline.length_pos isOpen_ball isBounded_ball
      (convex_ball _ _) hnB V vV w).symm.trans (hvV.2 w)
  refine ⟨v, changeMixedWeight_weak_eigen IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) hnB V W (full_positive_measure hD hψ hb β n) vV hweak, ?_⟩
  have hrepN : scalarMap N vN.val =ᵐ[N.measure] scalarMap U u :=
    weightedRestrictPositive_scalar_ae IntervalBaseline.length_pos N U u
  have hrV : scalarMap V vV.val =ᵐ[volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))] scalarMap N vN.val :=
    V.ae_iff.mp (changeWeight_scalar_ae N V vN.val)
  have hrW : scalarMap W v.val =ᵐ[volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))] scalarMap V vV.val :=
    W.ae_iff.mp (changeWeight_scalar_ae V W vV.val)
  exact hrW.trans (hrV.trans (N.ae_iff.mp hrepN))

end HotSpots.CoreCold
