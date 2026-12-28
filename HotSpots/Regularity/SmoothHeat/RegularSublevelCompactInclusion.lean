import HotSpots.Regularity.SmoothHeat.RegularSublevelTruncation
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Heat.Approximation.L2RestrictionOperators
import HotSpots.Sobolev.Cylinder.SobolevRestriction

/-! The actual finite chart extension factors the inclusion through a ball.
This constructs compactness and the full Neumann spectrum on every nonempty
bounded regular sublevel, without assuming convexity or spectral data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Sobolev
variable {n : ℕ} {q : Space (n + 1) → ℝ} {c : ℝ}

theorem regular_sublevel_scalarMap_compact (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0) :
    IsCompactOperator (scalarMap {y | q y < c}) := by
  let D := {y | q y < c}
  have hD : IsOpen D := isOpen_lt hq.continuous continuous_const
  obtain ⟨E, hE⟩ := exists_regular_sublevel_h1_extension_operator hq hb hr
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Space (n + 1))
  let B := Metric.ball (0 : Space (n + 1)) R
  have hDB : D ⊆ B := hR
  let T := (restrict (subset_univ B)).comp E
  have hm : volume.restrict D = (volume.restrict B).restrict D :=
    (Measure.restrict_restrict_of_subset hDB).symm
  let r : ScalarL2 B →L[ℝ] ScalarL2 D := L2Restriction.restrictL hD.measurableSet hm
  have he : scalarMap D = r.comp ((scalarMap B).comp T) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    change scalarMap D u =ᵐ[volume.restrict D] r (scalarMap B (T u))
    apply EventuallyEq.symm
    have ht : scalarMap B (T u) =ᵐ[volume.restrict D] scalarMap univ (E u) := by
      simpa only [T, ContinuousLinearMap.comp_apply] using!
        (ae_restrict_of_ae_restrict_of_subset hDB (restrict_scalar (subset_univ B) (E u)))
    exact (L2Restriction.restrict_ae hm _).trans (ht.trans (hE u))
  rw [he]
  exact ((scalarMap_isCompactOperator Metric.isOpen_ball Metric.isBounded_ball
    (convex_ball _ _)).comp_clm T).clm_comp r

end HotSpots.Sobolev

namespace HotSpots.WeightedSobolev
variable {n : ℕ} {q : Space (n + 1) → ℝ} {c : ℝ}

theorem regular_sublevel_scalarMap_compact (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (W : Weight {y | q y < c}) : IsCompactOperator (scalarMap W) := by
  have he : scalarMap W = (W.fromBase ℝ).comp
      ((Sobolev.scalarMap {y | q y < c}).comp (toBaseGraph W)) := by
    apply ContinuousLinearMap.ext
    intro u
    change scalarMap W u = W.fromBase ℝ (W.toBase ℝ (scalarMap W u))
    exact (W.fromBase_toBase ℝ (scalarMap W u)).symm
  rw [he]
  exact ((Sobolev.regular_sublevel_scalarMap_compact hq hb hr).comp_clm
    (toBaseGraph W)).clm_comp (W.fromBase ℝ)

def regularSublevelSpectrum (hq : ContDiff ℝ ∞ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hn : ({y | q y < c} : Set _).Nonempty) (W : Weight {y | q y < c}) :
    CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)) :=
  Variational.compactSpectrum (scalarMap W)
    (scalarMap_denseRange W (isOpen_lt hq.continuous continuous_const))
    (regular_sublevel_scalarMap_compact hq hb hr W)
    (scalarL2_not_finiteDimensional W (Nat.succ_pos n)
      (isOpen_lt hq.continuous continuous_const) hb hn)

end HotSpots.WeightedSobolev
