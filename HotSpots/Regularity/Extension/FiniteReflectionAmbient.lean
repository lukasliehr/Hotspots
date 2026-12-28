import HotSpots.Regularity.Extension.FiniteReflectionJets
import HotSpots.Regularity.Extension.AxialScalingMeasure
import HotSpots.Regularity.Extension.SlabL2JoinOperator
import HotSpots.Regularity.Extension.FiniteLpSum

/-! The reflection formula defines a bounded linear operation on every finite
L2 array. Its action on smooth arrays is exactly the constructed weak extension. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteReflection
open Cylinder
variable {n m : ℕ} {a b : ℝ} {B : Set (Space n)}

def leftL (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (w : WeakArray.Word (n + 1) m) : WeakPartial.Scalar (slab 0 b B) →L[ℝ] WeakPartial.Scalar (slab a 0 B) :=
  ∑ j : Fin m, factor w j • AxialScaling.scalar (node j) (node_ne_zero j) (hsample j)

theorem leftL_apply (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (w : WeakArray.Word (n + 1) m) (f : WeakPartial.Scalar (slab 0 b B)) :
    leftL hsample w f = ∑ j : Fin m, factor w j • AxialScaling.scalar (node j) (node_ne_zero j) (hsample j) f := by
  simp [leftL]

theorem leftL_smooth_ae
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (φ : SmoothWeakArray.Test (n + 1)) (w : WeakArray.Word (n + 1) m) :
    leftL hsample w (SmoothWeakArray.scalar (slab 0 b B) (SmoothWeakArray.component φ w))
      =ᵐ[volume.restrict (slab a 0 B)] leftJet φ w := by
  let f := SmoothWeakArray.scalar (slab 0 b B) (SmoothWeakArray.component φ w)
  have hj (j : Fin m) : (factor w j • AxialScaling.scalar (node j) (node_ne_zero j) (hsample j) f :
      WeakPartial.Scalar (slab a 0 B)) =ᵐ[volume.restrict (slab a 0 B)]
      fun x => factor w j * SmoothWeakArray.component φ w (AxialScaling.linear n (node j) x) := by
    filter_upwards [Lp.coeFn_smul (factor w j) (AxialScaling.scalar (node j) (node_ne_zero j) (hsample j) f),
      AxialScaling.scalar_ae (node j) (node_ne_zero j) (hsample j) f,
      AxialScaling.scalar_congr_ae (node j) (node_ne_zero j) (hsample j)
        (SmoothWeakArray.scalar_ae (D := slab 0 b B) (SmoothWeakArray.component φ w))] with x hsm he hφ
    rw [hsm, Pi.smul_apply, smul_eq_mul, he]
    exact congrArg (fun z => factor w j * z) hφ
  rw [leftL_apply]
  filter_upwards [l2_sum_ae Finset.univ (fun j : Fin m => factor w j • AxialScaling.scalar (node j) (node_ne_zero j) (hsample j) f),
    ae_all_iff.mpr hj] with x hs hx
  rw [hs, leftJet_apply]
  exact Finset.sum_congr rfl (fun j _ => hx j)

def componentL (ha : a ≤ 0) (hb : 0 ≤ b) (ho : IsOpen B)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (w : WeakArray.Word (n + 1) m) : WeakPartial.Scalar (slab 0 b B) →L[ℝ] WeakPartial.Scalar (slab a b B) :=
  (l2joinL ha hb ho).comp ((leftL hsample w).prod (ContinuousLinearMap.id ℝ _))

def ambientL (ha : a ≤ 0) (hb : 0 ≤ b) (ho : IsOpen B)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B) :
    WeakArray.Ambient (slab 0 b B) m →L[ℝ] WeakArray.Ambient (slab a b B) m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : WeakArray.Word (n + 1) m => WeakPartial.Scalar (slab a b B))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun w => (componentL ha hb ho hsample w).comp (WeakArray.component (slab 0 b B) m w)))

theorem ambientL_apply (ha : a ≤ 0) (hb : 0 ≤ b) (ho : IsOpen B)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (u : WeakArray.Ambient (slab 0 b B) m) (w : WeakArray.Word (n + 1) m) :
    ambientL ha hb ho hsample u w = l2join ha hb ho (leftL hsample w (u w)) (u w) := rfl

theorem ambientL_smooth (ha : a < 0) (hb : 0 < b) (ho : IsOpen B)
    (hB : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (φ : SmoothWeakArray.Test (n + 1)) :
    ambientL ha.le hb.le ho hsample (SmoothWeakArray.ambient (slab 0 b B) m φ) =
      (smoothExtension ha hb ho hB hc hn φ).val := by
  apply PiLp.ext
  intro w
  rw [ambientL_apply]
  apply Lp.ext
  apply slab_ae_of_halves ha.le hb.le
  · filter_upwards [l2join_left_ae ha.le hb.le ho
        (leftL hsample w (SmoothWeakArray.scalar (slab 0 b B) (SmoothWeakArray.component φ w)))
        (SmoothWeakArray.scalar (slab 0 b B) (SmoothWeakArray.component φ w)),
      leftL_smooth_ae hsample φ w,
      (smoothExtension_component_ae ha hb ho hB hc hn φ w).filter_mono
        (ae_mono (Measure.restrict_mono (slab_mono le_rfl hb.le) le_rfl)),
      joinAt_left_ae ho (leftJet φ w) (SmoothWeakArray.component φ w) (fun _ => 0)] with x hj hl he hp
    exact hj.trans (hl.trans (hp.symm.trans he.symm))
  · filter_upwards [l2join_right_ae ha.le hb.le ho
        (leftL hsample w (SmoothWeakArray.scalar (slab 0 b B) (SmoothWeakArray.component φ w)))
        (SmoothWeakArray.scalar (slab 0 b B) (SmoothWeakArray.component φ w)),
      SmoothWeakArray.scalar_ae (D := slab 0 b B) (SmoothWeakArray.component φ w),
      (smoothExtension_component_ae ha hb ho hB hc hn φ w).filter_mono
        (ae_mono (Measure.restrict_mono (slab_mono ha.le le_rfl) le_rfl)),
      joinAt_right_ae ho (leftJet φ w) (SmoothWeakArray.component φ w) (fun _ => 0)] with x hj hr he hp
    exact hj.trans (hr.trans (hp.symm.trans he.symm))

end HotSpots.FiniteReflection
