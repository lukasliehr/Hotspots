import HotSpots.Regularity.BoundaryH2.BoundaryWeakEquation

/-! The literal cutoff difference test in the full Neumann weak equation,
followed by tangential discrete integration by parts on the half space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
variable {n : ℕ} {s R h : ℝ}
open Rectangles WeakDifference BoundaryDifference

theorem indicator_memLp {d : ℕ} {D H : Set (Space d)} (hD : MeasurableSet D)
    {E : Type*} [NormedAddCommGroup E] {f : Space d → E}
    (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (D.indicator f) 2 (volume.restrict H) :=
  ((memLp_indicator_iff_restrict hD).mpr hf).mono_measure Measure.restrict_le_self

theorem discrete_identity (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {u f : Space (n + 1) → ℝ} {Du G : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (halfBox n R) u Du)
    (hflux : MemLp (fun x => A x (Du x)) 2 (volume.restrict (halfBox n R)))
    (hG : MemLp G 2 (volume.restrict (halfBox n R)))
    (heq : WeakEquation R A Du f G) :
    (∫ x in halfSpace n,
      inner ℝ (raw (EuclideanSpace.single a 1) h ((halfBox n R).indicator (fun y => A y (Du y))) x)
        (derivative s η a h u Du x)) =
      -(∫ x in halfSpace n, (halfBox n R).indicator f x *
        raw (EuclideanSpace.single a 1) (-h) (value s η a h u) x) +
      ∫ x in halfSpace n,
        inner ℝ (raw (EuclideanSpace.single a 1) h ((halfBox n R).indicator G) x)
          (derivative s η a h u Du x) := by
  have hR : 0 < R := by linarith [abs_nonneg h]
  have hv := value_weak hs hsmall η hη a ha hu
  have ht := test_weak hs hsmall η hη a ha hu
  have hw := halfSpace_equation hR heq ht (test_support hs hsmall η hη a ha u)
  simp only [test, testDerivative, Pi.neg_apply, inner_neg_right, mul_neg, integral_neg] at hw
  have hA := InvariantDifference.integral_raw (EuclideanSpace.single a 1)
    (halfSpace_shift a ha) h (indicator_memLp (halfBox_open n R).measurableSet hflux) hv.2.1
  have hB := InvariantDifference.integral_raw (EuclideanSpace.single a 1)
    (halfSpace_shift a ha) h (indicator_memLp (halfBox_open n R).measurableSet hG) hv.2.1
  linarith

end HotSpots.BoundaryPDE
