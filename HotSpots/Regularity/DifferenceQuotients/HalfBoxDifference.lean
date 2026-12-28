import HotSpots.Regularity.DifferenceQuotients.CoordinateBoxes
import HotSpots.Regularity.DifferenceQuotients.RectangleDifferenceBounds
import HotSpots.Regularity.DifferenceQuotients.LocalDifferenceConverse

/-! The stated exact tangential estimates and converse on the full smaller
half box, with no shrinking away from its physical flat face. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Rectangles
variable {n : ℕ} {r R h : ℝ}

theorem halfBox_difference_norm_le (hr : 0 < r) (hsmall : r + |h| < R) (hh : h ≠ 0)
    (f : Lp ℝ 2 (volume.restrict (halfBox n R)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (halfBox n R)))
    (hf : HasH1Gradient (halfBox n R) f G) (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    ‖L2Translation.domainDifference (halfBox n r) (halfBox_open n R).measurableSet f
      (EuclideanSpace.single a 1) h‖ ≤ ‖coordinateClass (halfBox n R) a G‖ := by
  have hrR : r < R := by linarith [abs_nonneg h]
  apply box_difference_norm_le (halfLower_lt (hr.trans hrR)) f G hf a
    (halfLower_antitone hrR.le) (fun _ => hrR.le) hh
  · simp only [halfLower, if_neg ha]
    linarith
  · exact hsmall.le

theorem halfBox_difference_tendsto (hr : 0 < r) (hrR : r < R)
    (f : Lp ℝ 2 (volume.restrict (halfBox n R)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (halfBox n R)))
    (hf : HasH1Gradient (halfBox n R) f G) (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    ∃ g : Lp ℝ 2 (volume.restrict (halfBox n r)),
      g =ᵐ[volume.restrict (halfBox n r)] (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) ∧
      Tendsto (L2Translation.domainDifference (halfBox n r) (halfBox_open n R).measurableSet f
        (EuclideanSpace.single a 1)) (𝓝[≠] 0) (𝓝 g) := by
  apply box_difference_tendsto (halfLower_lt (hr.trans hrR)) f G hf a
    (halfLower_antitone hrR.le) (fun _ => hrR.le)
  · simp only [halfLower, if_neg ha]
    linarith
  · exact hrR

theorem fullBox_difference_norm_le (hr : 0 < r) (hsmall : r + |h| < R) (hh : h ≠ 0)
    (f : Lp ℝ 2 (volume.restrict (fullBox (n + 1) R)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (fullBox (n + 1) R)))
    (hf : HasH1Gradient (fullBox (n + 1) R) f G) (a : Fin (n + 1)) :
    ‖L2Translation.domainDifference (fullBox (n + 1) r) (box_open _ _).measurableSet f
      (EuclideanSpace.single a 1) h‖ ≤ ‖coordinateClass (fullBox (n + 1) R) a G‖ := by
  have hrR : r < R := by linarith [abs_nonneg h]
  apply box_difference_norm_le (fun _ => by linarith) f G hf a
    (fun _ => by linarith) (fun _ => hrR.le) hh <;> linarith

theorem fullBox_difference_tendsto (hr : 0 < r) (hrR : r < R)
    (f : Lp ℝ 2 (volume.restrict (fullBox (n + 1) R)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (fullBox (n + 1) R)))
    (hf : HasH1Gradient (fullBox (n + 1) R) f G) (a : Fin (n + 1)) :
    ∃ g : Lp ℝ 2 (volume.restrict (fullBox (n + 1) r)),
      g =ᵐ[volume.restrict (fullBox (n + 1) r)] (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) ∧
      Tendsto (L2Translation.domainDifference (fullBox (n + 1) r) (box_open _ _).measurableSet f
        (EuclideanSpace.single a 1)) (𝓝[≠] 0) (𝓝 g) := by
  apply box_difference_tendsto (fun _ => by linarith) f G hf a
    (fun _ => by linarith) (fun _ => hrR.le) <;> linarith

theorem halfBox_difference_converse (hr : 0 < r) (hrR : r ≤ R)
    (f : Lp ℝ 2 (volume.restrict (halfBox n R))) (a : Fin (n + 1))
    {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ h : ℝ, 0 < h → h < ε →
      ‖L2Translation.domainDifference (halfBox n r) (halfBox_open n R).measurableSet f
        (EuclideanSpace.single a 1) h‖ ≤ C) :
    ∃ g : Lp ℝ 2 (volume.restrict (halfBox n r)),
      HasWeakPartial (halfBox n r) (EuclideanSpace.single a 1) f g ∧ ‖g‖ ≤ C :=
  WeakPartial.exists_of_uniform_local_bound (Nat.succ_pos n) (halfBox_open n r)
    (halfBox_bounded n r) (halfBox_convex n r) (halfBox_nonempty hr)
    (halfBox_open n R).measurableSet (box_subset (halfLower_antitone hrR) (fun _ => hrR)) f
    (EuclideanSpace.single a 1) hε hC

end HotSpots.Rectangles
