import HotSpots.Core.SpectralGap.CylinderAxialLift
import HotSpots.Sobolev.Cylinder.SlabTrace

/-! Actual graph functions for affine axial barriers on arbitrary slabs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

theorem memLp_of_continuousOn_closure {d : ℕ} {U : Set (Space d)}
    {E : Type*} [NormedAddCommGroup E] {f : Space d → E}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hf : ContinuousOn f (closure U)) :
    MemLp f 2 (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet) M
    ((ae_restrict_mem ho.measurableSet).mono fun z hz => hM z (subset_closure hz))

namespace Cylinder

def affineAxial (n : ℕ) (s k : ℝ) (z : Space (n + 1)) : ℝ := 1 + k * (axial n z - s)

theorem affineAxial_continuous (n : ℕ) (s k : ℝ) : Continuous (affineAxial n s k) := by
  exact continuous_const.add (continuous_const.mul ((axial n).continuous.sub continuous_const))

theorem affineAxial_hasH1Gradient {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (s k : ℝ) :
    HasH1Gradient (slab a b B) (affineAxial n s k) (fun _ => k • axis n) := by
  have hd (z : Space (n + 1)) :
      HasFDerivAt (affineAxial n s k) (k • axial n) z := by
    apply axialLift_hasFDerivAt (φ := fun t => 1 + k * (t - s)) (g := fun _ => k)
    convert ((((hasDerivAt_id (axial n z)).sub_const s).const_mul k).const_add 1) using 1 <;>
      first | rfl | simp only [mul_one]
  have hg (z : Space (n + 1)) : gradient (affineAxial n s k) z = k • axis n := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, (hd z).fderiv]
    simp only [smul_apply, smul_eq_mul, real_inner_smul_left,
      ← real_inner_comm (axis n) v, inner_axis]
  have hgfun : gradient (affineAxial n s k) = fun _ => k • axis n := funext hg
  have h := hasH1Gradient_of_differentiableOn (K := slab a b B) (slab_open ho)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (memLp_of_continuousOn_closure (slab_open ho) (slab_bounded hb)
      (affineAxial_continuous n s k).continuousOn)
    (memLp_of_continuousOn_closure (slab_open ho) (slab_bounded hb)
      (f := gradient (affineAxial n s k)) (by rw [hgfun]; exact continuousOn_const))
  exact h.congr EventuallyEq.rfl (Eventually.of_forall hg)

def affineSlabGraph {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : WeightedSobolev.Weight (slab a b B))
    (s k : ℝ) : WeightedSobolev.graph W :=
  WeightedSobolev.ofHasH1Gradient W (affineAxial_hasH1Gradient ho hb s k)

theorem affineSlabGraph_scalar {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : WeightedSobolev.Weight (slab a b B))
    (s k : ℝ) :
    WeightedSobolev.scalarMap W (affineSlabGraph ho hb W s k) =ᵐ[W.measure] affineAxial n s k :=
  WeightedSobolev.scalar_ofHasH1Gradient W _

theorem affineSlabGraph_gradient {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : WeightedSobolev.Weight (slab a b B))
    (s k : ℝ) :
    WeightedSobolev.gradientMap W (affineSlabGraph ho hb W s k) =ᵐ[W.measure] (fun _ => k • axis n) :=
  WeightedSobolev.gradient_ofHasH1Gradient W _

theorem affineSlabGraph_trace {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (W : WeightedSobolev.Weight (slab a b B)) (s k : ℝ) (right : Bool) :
    weightedSlabTrace hab ho hb hc hn right W (affineSlabGraph ho hb W s k)
      =ᵐ[volume.restrict B] (fun _ => 1 + k * (slabEndpoint a b right - s)) := by
  have h := weightedSlabTrace_of_continuous_rep hab ho hb hc hn right W
    (affineSlabGraph ho hb W s k) (affineAxial_continuous n s k).continuousOn
    (affineSlabGraph_scalar ho hb W s k)
  refine h.trans (Eventually.of_forall fun y => ?_)
  change 1 + k * ((coordinate n (point n (slabEndpoint a b right, y))).1 - s) = _
  rw [coordinate_point]

end Cylinder
end HotSpots
