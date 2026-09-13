import HotSpots.Foundations.ActualNormalizedWingCore
import HotSpots.Foundations.WingFiniteHeatBounds

/-! The actual finite eigenfunctions and their clipped ordinary-heat limit, in one reusable family. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeightedSobolev
local instance finiteFamilyCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) :=
  wingHeatCompact n m

structure ActualFiniteWingFamily {n : ℕ} {c m : ℝ≥0} (hn : 0 < n) (hm : 0 < (m : ℝ))
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum (c : ℝ) y ≤ (m : ℝ) ^ 2)
    (lam0 : ℝ) (Q : ℝ≥0) (core : Space (n + 1) → ℝ) where
  K : ℝ≥0
  E : Space (n + 1) → ℝ
  extension_lipschitz : LipschitzWith K E
  extension_convex : ConvexOn ℝ univ E
  extension_positive : ∀ z ∈ neighborhood n m, 1 ≤ E z
  u : ∀ ell : ℝ, graph (weight c.coe_nonneg hm hM hn extension_lipschitz ell)
  eigen : ∀ ell, IsFormEigenfunction (weight c.coe_nonneg hm hM hn extension_lipschitz ell)
    (firstValue c.coe_nonneg hm hM hn extension_lipschitz ell) (u ell)
  unit : ∀ ell, (∫ z, scalarMap (weight c.coe_nonneg hm hM hn extension_lipschitz ell) (u ell) z ^ 2
    ∂probability c.coe_nonneg hm hM hn extension_lipschitz ell) = 1
  value_tendsto : Tendsto (firstValue c.coe_nonneg hm hM hn extension_lipschitz) atTop (𝓝 lam0)
  f : ℝ → Space (n + 1) → ℝ
  phi : Space (n + 1) → ℝ
  profile : ClippedCoreProfile m c Q core phi
  eventual : ∀ᶠ ell : ℝ in atTop,
    Module.finrank ℝ (Variational.formEigenspace
      (scalarMap (weight c.coe_nonneg hm hM hn extension_lipschitz ell))
      (firstValue c.coe_nonneg hm hM hn extension_lipschitz ell)) = 1 ∧
    0 < maxOn (closure (domain n m)) (fun x => |f ell x|) ∧
    ContinuousOn (f ell) (closure (domain n m)) ∧
    scalarMap (weight c.coe_nonneg hm hM hn extension_lipschitz ell) (u ell)
      =ᵐ[(weight c.coe_nonneg hm hM hn extension_lipschitz ell).measure] f ell ∧
    maxOn (closure (domain n m))
      (fun x => f ell x / maxOn (closure (domain n m)) (fun x => |f ell x|)) = 1
  heat_tendsto : ∀ T : ℝ≥0, TendstoUniformlyOn
    (fun ell => rescaledHeat hn hm (firstValue c.coe_nonneg hm hM hn extension_lipschitz ell)
      (continuousRestriction (closure (domain n m))
        (fun x => f ell x / maxOn (closure (domain n m)) (fun x => |f ell x|))))
    (rescaledHeat hn hm lam0 (continuousRestriction (closure (domain n m)) phi)) atTop (Icc 0 T)

variable {astar δ T : ℝ} {hstar : astar ∈ Ioo (0 : ℝ) (3 / 4)} {hδ : 0 < δ}
  {H : CoreTransverse.TransverseRealization hstar hδ T}
  {n : ℕ} {hn : 0 < n} {c : ℝ≥0} {hc : 0 < (c : ℝ)}

theorem NormalizedWingCore.actual_family (W : NormalizedWingCore H hn c hc)
    {m : ℝ≥0} (hm : 0 < (m : ℝ))
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum (c : ℝ) y ≤ (m : ℝ) ^ 2)
    (hlarge : 4 * (c : ℝ) * (2 * Real.sqrt n) ^ 2 ≤ (m : ℝ) ^ 2) :
    Nonempty (ActualFiniteWingFamily hn hm hM
      (CoreMixed.coreValue H.core.penalty_pos.le (CoreMixed.detector_contDiff astar hδ)
        H.core.drift_gt_two.le (Detector.gaussianMargin (Detector.width astar δ)) n) W.Q W.core.value) := by
  obtain ⟨K, E, hE, hV, he, hP, F, hO, hLambda⟩ := W.family m hm hM
  have hq : LipschitzOnWith W.Q
      (fun y => W.representative (point n (4, y)) /
        maxOn (closure (CorePotential.core n)) (fun x => |W.representative x|))
      (closedBall (0 : Space n) (2 * Real.sqrt n)) := by
    simpa only [W.value_eq] using W.trace_lipschitz
  obtain ⟨f, phi, L, hM0, hLip, hp, hlim, hdata, happrox, hheat⟩ :=
    actual_fixed_core_wing_profile hn hm hlarge hM hE he hV F hO hLambda W.continuous W.represents hq
  have hclip := ClippedCoreProfile.of_uniform_profile hn hm hLip hp hlim
    (hdata.mono fun _ hh => ⟨hh.2.2.1, hh.2.1⟩) happrox
  rw [← W.value_eq] at hclip
  refine ⟨{ K := K
            E := E
            extension_lipschitz := hE
            extension_convex := hV
            extension_positive := hP
            u := F
            eigen := hO.eigen
            unit := hO.unit
            value_tendsto := hLambda
            f := f
            phi := phi
            profile := hclip
            eventual := ?_
            heat_tendsto := hheat }⟩
  filter_upwards [hdata] with ell hh
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩

end HotSpots.Wing
