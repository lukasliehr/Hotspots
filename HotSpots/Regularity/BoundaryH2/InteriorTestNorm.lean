import HotSpots.Regularity.BoundaryH2.BoundaryTestNorm
import HotSpots.Regularity.BoundaryH2.InteriorDifferenceTest
import HotSpots.Regularity.BoundaryH2.WholeSpaceDifferenceBound

/-! The actual test and its gradient have norm at most X plus a fixed
cutoff constant times the original H1 gradient norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorEnergy
open Rectangles WeakDifference BoundaryEnergy
variable {d n : ℕ} {D : Set (Space d)} {s R h : ℝ}

theorem derivative_eq (η : SmoothCutoff.Coefficient (n + 1)) (s h : ℝ)
    (a : Fin (n + 1)) (u : Space (n + 1) → ℝ) (Du : Space (n + 1) → Space (n + 1)) :
    InteriorDifference.derivative s η a h u Du =
      (interiorBox n s).indicator (testGradient η (EuclideanSpace.single a 1) h u Du) := by
  unfold InteriorDifference.derivative
  congr 1
  funext x
  exact (testGradient_eq η _ h u Du x).symm

theorem derivative_size_le (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    (η : SmoothCutoff.Coefficient (n + 1)) (hηb : ∀ x, |η x| ≤ 1)
    (a : Fin (n + 1))
    {u : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u Du)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖gradient η x‖ ≤ C) :
    L2Raw.size (volume.restrict (wholeSpace n)) (InteriorDifference.derivative s η a h u Du) ≤
      L2Raw.size (volume.restrict (interiorBox n s)) (principal η (EuclideanSpace.single a 1) h Du) +
        (2 * C) * L2Raw.size (volume.restrict (interiorBox n R)) Du := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  have hshift := interiorBox_shift hs hsmall a
  have hq := raw_memLp_on (EuclideanSpace.single a 1) h hsub hshift hu.1
  have hz := raw_memLp_on (EuclideanSpace.single a 1) h hsub hshift hu.2.1
  rw [derivative_eq, L2Raw.indicator_size (interiorBox_open n s).measurableSet
    (interiorBox_subset_wholeSpace hs) (testGradient_memLp η _ h hq hz)]
  have he := (edge_size_le η _ h hq hC hb).trans
    (mul_le_mul_of_nonneg_left (fullBox_raw_size_le hs hsmall hh hu a) (by positivity))
  have ht := testGradient_size_le η _ h hq hz hηb
  linarith

theorem test_size_le (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (hηb : ∀ x, |η x| ≤ 1) (a : Fin (n + 1))
    {u : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u Du)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖gradient η x‖ ≤ C) :
    L2Raw.size (volume.restrict (wholeSpace n))
      (raw (EuclideanSpace.single a 1) (-h) (InteriorDifference.value s η a h u)) ≤
      L2Raw.size (volume.restrict (interiorBox n s)) (principal η (EuclideanSpace.single a 1) h Du) +
        (2 * C) * L2Raw.size (volume.restrict (interiorBox n R)) Du := by
  have hv := InteriorDifference.value_weak hs hsmall η hη a hu
  have hz : ∀ᵐ x ∂volume.restrict (wholeSpace n), x ∉ fullBox (n + 1) s →
      InteriorDifference.value s η a h u x = 0 := Eventually.of_forall fun x hx =>
    InteriorDifference.value_support η a h s u x (fun he => hx (hη he))
  exact (wholeSpace_raw_size_le hs (neg_ne_zero.mpr hh) hv hz a).trans
    (derivative_size_le hs hsmall hh η hηb a hu hC hb)

end HotSpots.InteriorEnergy
