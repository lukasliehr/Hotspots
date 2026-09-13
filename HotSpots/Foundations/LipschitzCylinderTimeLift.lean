import HotSpots.Foundations.ProductCylinderGeometry
import HotSpots.Foundations.ClosureContinuousL2
import HotSpots.Foundations.LipschitzWeakGradient

/-! Evaluation of a time-dependent continuous base family along a fiber
time function is Lipschitz in the original full Euclidean coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal

namespace HotSpots.ProductCylinder
open Barrel WeightedSobolev
variable {k p : ℕ} {D A : Set (Space k)} {B : Set (Space p)}
  [CompactSpace (closure D)]

def timeLift (F : ℝ → C(closure D, ℝ)) (tau : Space p → ℝ) (z : Space (k + p)) : ℝ :=
  closureExtend (F (tau (fiberMap k p z))) (baseMap k p z)

theorem timeLift_lipschitz {F : ℝ → C(closure D, ℝ)} {tau : Space p → ℝ}
    {I : Set ℝ} {Mt Mx Mr : ℝ≥0} (hA : A ⊆ closure D)
    (ht : LipschitzOnWith Mt F I) (hx : ∀ t ∈ I, LipschitzWith Mx (F t))
    (hr : LipschitzOnWith Mr tau B) (hmap : MapsTo tau B I) :
    LipschitzOnWith (Mx + Mt * Mr) (timeLift (p := p) F tau) (domain A B) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz v hv
  let x : closure D := ⟨baseMap k p z,hA hz.1⟩
  let y : closure D := ⟨baseMap k p v,hA hv.1⟩
  have htz := hmap hz.2
  have htv := hmap hv.2
  have hb : dist (baseMap k p z) (baseMap k p v) ≤ dist z v := by
    simpa only [dist_eq_norm, map_sub] using baseMap_norm_le k p (z-v)
  have hf : dist (fiberMap k p z) (fiberMap k p v) ≤ dist z v := by
    simpa only [dist_eq_norm, map_sub] using fiberMap_norm_le k p (z-v)
  have htime : dist (F (tau (fiberMap k p z)) y) (F (tau (fiberMap k p v)) y) ≤
      (Mt : ℝ) * (Mr : ℝ) * dist z v := by
    have heval : dist (F (tau (fiberMap k p z)) y) (F (tau (fiberMap k p v)) y) ≤
        dist (F (tau (fiberMap k p z))) (F (tau (fiberMap k p v))) := by
      simpa only [dist_eq_norm, ContinuousMap.sub_apply] using
        (F (tau (fiberMap k p z)) - F (tau (fiberMap k p v))).norm_coe_le_norm y
    exact (heval.trans (ht.dist_le_mul _ htz _ htv)).trans
      ((mul_le_mul_of_nonneg_left
        ((hr.dist_le_mul _ hz.2 _ hv.2).trans (mul_le_mul_of_nonneg_left hf Mr.coe_nonneg))
        Mt.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
  have hspace : dist (F (tau (fiberMap k p z)) x) (F (tau (fiberMap k p z)) y) ≤
      (Mx : ℝ) * dist z v := by
    exact ((hx _ htz).dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hb Mx.coe_nonneg)
  have heq : (Mx : ℝ) * dist z v + (Mt : ℝ) * (Mr : ℝ) * dist z v =
      ((Mx + Mt * Mr : ℝ≥0) : ℝ) * dist z v := by
    simp only [NNReal.coe_add, NNReal.coe_mul]
    ring
  have hfinal := ((dist_triangle (F (tau (fiberMap k p z)) x)
    (F (tau (fiberMap k p z)) y) (F (tau (fiberMap k p v)) y)).trans
      (add_le_add hspace htime)).trans_eq heq
  change dist (closureExtend (F (tau (fiberMap k p z))) (baseMap k p z))
      (closureExtend (F (tau (fiberMap k p v))) (baseMap k p v)) ≤
        ((Mx + Mt * Mr : ℝ≥0) : ℝ) * dist z v
  rw [closureExtend_apply _ (show baseMap k p z ∈ closure D from hA hz.1),
    closureExtend_apply _ (show baseMap k p v ∈ closure D from hA hv.1)]
  exact hfinal

theorem timeLift_hasH1Gradient (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (oB : IsOpen B) (bB : Bornology.IsBounded B)
    {F : ℝ → C(closure D, ℝ)} {tau : Space p → ℝ}
    {I : Set ℝ} {Mt Mx Mr : ℝ≥0}
    (ht : LipschitzOnWith Mt F I) (hx : ∀ t ∈ I, LipschitzWith Mx (F t))
    (hr : LipschitzOnWith Mr tau B) (hmap : MapsTo tau B I) :
    HasH1Gradient (domain D B) (timeLift (p := p) F tau) (gradient (timeLift (p := p) F tau)) :=
  LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded (domain_open ho oB) (domain_bounded hb bB)
    (timeLift_lipschitz subset_closure ht hx hr hmap)

end HotSpots.ProductCylinder

