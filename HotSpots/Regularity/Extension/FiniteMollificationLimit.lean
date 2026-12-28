import HotSpots.Regularity.Extension.FiniteMollification
import HotSpots.Regularity.Extension.WeakArrayConvergence
import HotSpots.Sobolev.Approximation.DomainMollification
import HotSpots.Sobolev.Calculus.SobolevLimit

/-! The finitely many actual mollified derivative components converge strongly,
and therefore converge in the complete finite-array norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeakArrayMollification
open Mollification
variable {d m : ℕ} {O D : Set (Space d)}

theorem scalar_tendsto (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hD : MeasurableSet D) (hDO : D ⊆ O) (k : ℕ → ProbabilityKernel d)
    (hk : ∀ j, ContDiff ℝ ∞ (k j)) (hkc : ∀ j, HasCompactSupport (k j))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ j, tsupport (k j) ⊆ Metric.closedBall (0 : Space d) (r j)) (f : WeakPartial.Scalar O) :
    Tendsto (fun j => scalar (D := D) hO hbO (hk j) (hkc j) f) atTop
      (𝓝 (L2Restriction.restrict (Measure.restrict_restrict_of_subset hDO).symm f)) := by
  have hfD : MemLp f 2 (volume.restrict D) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono_set volume hDO)
  have he : hfD.toLp f = L2Restriction.restrict (Measure.restrict_restrict_of_subset hDO).symm f :=
    Lp.ext (hfD.coeFn_toLp.trans (L2Restriction.restrict_ae (Measure.restrict_restrict_of_subset hDO).symm f).symm)
  have ht := Sobolev.toLp_tendsto_of_integral_error
    (fun j => test_memLp (K := D) (mollify_contDiff hO (Lp.memLp f) (hk j) (hkc j))
      (mollify_compactSupport hbO (hkc j) f)) hfD
    (scalar_error_tendsto k r hr hs hO hD hDO (Lp.memLp f))
  simpa only [scalar, he] using ht

theorem onArray_tendsto (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hD : MeasurableSet D) (hDO : D ⊆ O) (k : ℕ → ProbabilityKernel d)
    (hk : ∀ j, ContDiff ℝ ∞ (k j)) (hkc : ∀ j, HasCompactSupport (k j))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ j, tsupport (k j) ⊆ Metric.closedBall (0 : Space d) (r j))
    (hbuffer : ∀ j x, x ∈ D → tsupport (fun y => k j (x - y)) ⊆ O) (u : WeakArray.graph O m) :
    Tendsto (fun j => onArray hO hbO hD (hk j) (hkc j) (hbuffer j) u) atTop
      (𝓝 (WeakArray.restrict hDO u)) := by
  apply WeakArray.tendsto_of_components
  intro w
  exact scalar_tendsto hO hbO hD hDO k hk hkc r hr hs (u.val w)

end HotSpots.WeakArrayMollification
