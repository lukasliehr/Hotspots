import HotSpots.Regularity.BoundaryH2.InteriorWeakEquation
import HotSpots.Regularity.BoundaryH2.BoundaryDiscreteIdentity

/-! Insert the compact interior quotient test and use exact discrete
integration by parts on the whole space, in every coordinate direction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
variable {n : ℕ} {s R h : ℝ}
open Rectangles WeakDifference InteriorDifference
open BoundaryPDE (indicator_memLp)

theorem discrete_identity (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1))
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {u f : Space (n + 1) → ℝ} {Du G : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u Du)
    (hflux : MemLp (fun x => A x (Du x)) 2 (volume.restrict (interiorBox n R)))
    (hG : MemLp G 2 (volume.restrict (interiorBox n R)))
    (heq : WeakEquation R A Du f G) :
    (∫ x in wholeSpace n,
      inner ℝ (raw (EuclideanSpace.single a 1) h ((interiorBox n R).indicator (fun y => A y (Du y))) x)
        (derivative s η a h u Du x)) =
      -(∫ x in wholeSpace n, (interiorBox n R).indicator f x *
        raw (EuclideanSpace.single a 1) (-h) (value s η a h u) x) +
      ∫ x in wholeSpace n,
        inner ℝ (raw (EuclideanSpace.single a 1) h ((interiorBox n R).indicator G) x)
          (derivative s η a h u Du x) := by
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hv := value_weak hs hsmall η hη a hu
  have ht := test_weak hs hsmall η hη a hu
  have hw := wholeSpace_equation hR heq ht (test_support hs hsmall η hη a u)
  simp only [test, testDerivative, Pi.neg_apply, inner_neg_right, mul_neg, integral_neg] at hw
  have hA := InvariantDifference.integral_raw (EuclideanSpace.single a 1)
    (wholeSpace_shift a) h (indicator_memLp (interiorBox_open n R).measurableSet hflux) hv.2.1
  have hB := InvariantDifference.integral_raw (EuclideanSpace.single a 1)
    (wholeSpace_shift a) h (indicator_memLp (interiorBox_open n R).measurableSet hG) hv.2.1
  linarith

end HotSpots.InteriorPDE
