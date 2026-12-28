import HotSpots.Regularity.BoundaryH2.LocalCoefficientDifference
import HotSpots.Regularity.DifferenceQuotients.HalfBoxDifference
import HotSpots.Regularity.BoundaryH2.L2RawRestriction

/-! The local quotient estimates, expressed for actual raw weak
representatives rather than choices of L2 representatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Translation
variable {d : ℕ} {D S : Set (Space d)} {f : Space d → ℝ}

theorem domainDifference_raw_ae (hD : MeasurableSet D) (hf : MemLp f 2 (volume.restrict D))
    (v : Space d) (h : ℝ) (hSD : S ⊆ D) (hshift : S ⊆ Translation.domain (h • v) D) :
    domainDifference S hD (hf.toLp f) v h =ᵐ[volume.restrict S] WeakDifference.raw v h f := by
  filter_upwards [domainDifference_ae S hD (hf.toLp f) v h hSD hshift,
    WeakDifference.raw_congr_on v h hSD hshift hf.coeFn_toLp] with x hx hy
  rw [← WeakDifference.raw_real] at hx
  exact hx.trans hy

end HotSpots.L2Translation

namespace HotSpots.Rectangles
variable {n : ℕ} {r R h : ℝ}

theorem coordinateClass_norm_le {D : Set (Space (n + 1))} (a : Fin (n + 1))
    (G : Lp (Space (n + 1)) 2 (volume.restrict D)) :
    ‖coordinateClass D a G‖ ≤ ‖G‖ := by
  simpa only [one_mul] using! L2InnerMultiplier.value_norm_le
    (fun _ : Space (n + 1) => EuclideanSpace.basisFun (Fin (n + 1)) ℝ a)
    aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ => ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one a).le) G

theorem halfBox_raw_size_le (hr : 0 < r) (hsmall : r + |h| < R) (hh : h ≠ 0)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (halfBox n R) f G) (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    L2Raw.size (volume.restrict (halfBox n r)) (WeakDifference.raw (EuclideanSpace.single a 1) h f) ≤
      L2Raw.size (volume.restrict (halfBox n R)) G := by
  have hrR : r < R := by linarith [abs_nonneg h]
  have hSD : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have he := L2Translation.domainDifference_raw_ae (halfBox_open n R).measurableSet hf.1
    (EuclideanSpace.single a 1) h hSD (halfBox_shift hr hsmall a ha)
  rw [← L2Raw.size_congr he, L2Raw.size_lp, L2Raw.size_eq_norm hf.2.1]
  exact (halfBox_difference_norm_le hr hsmall hh (hf.1.toLp f) (hf.2.1.toLp G)
    (hf.congr hf.1.coeFn_toLp.symm hf.2.1.coeFn_toLp.symm) a ha).trans (coordinateClass_norm_le a _)

theorem fullBox_raw_size_le (hr : 0 < r) (hsmall : r + |h| < R) (hh : h ≠ 0)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (fullBox (n + 1) R) f G) (a : Fin (n + 1)) :
    L2Raw.size (volume.restrict (fullBox (n + 1) r)) (WeakDifference.raw (EuclideanSpace.single a 1) h f) ≤
      L2Raw.size (volume.restrict (fullBox (n + 1) R)) G := by
  have hrR : r < R := by linarith [abs_nonneg h]
  have hSD : fullBox (n + 1) r ⊆ fullBox (n + 1) R :=
    box_subset (fun _ => neg_le_neg hrR.le) (fun _ => hrR.le)
  have he := L2Translation.domainDifference_raw_ae (box_open _ _).measurableSet hf.1
    (EuclideanSpace.single a 1) h hSD (fullBox_shift hsmall a)
  rw [← L2Raw.size_congr he, L2Raw.size_lp, L2Raw.size_eq_norm hf.2.1]
  exact (fullBox_difference_norm_le hr hsmall hh (hf.1.toLp f) (hf.2.1.toLp G)
    (hf.congr hf.1.coeFn_toLp.symm hf.2.1.coeFn_toLp.symm) a).trans (coordinateClass_norm_le a _)

end HotSpots.Rectangles
