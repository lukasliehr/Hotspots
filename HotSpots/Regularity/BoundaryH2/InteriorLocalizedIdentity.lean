import HotSpots.Regularity.BoundaryH2.BoundaryLocalizedIdentity
import HotSpots.Regularity.BoundaryH2.InteriorDiscreteIdentity
import HotSpots.Regularity.BoundaryH2.WholeSpaceDifferenceBound

/-! Localize the whole-space discrete identity to the interior cutoff. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles WeakDifference BoundaryEnergy
open BoundaryPDE (integral_inner_indicator raw_indicator)
variable {n : ℕ} {s R h : ℝ}

theorem localized_identity (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1))
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {u f : Space (n + 1) → ℝ} {Du G : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (interiorBox n R) u Du)
    (hflux : MemLp (fun x => A x (Du x)) 2 (volume.restrict (interiorBox n R)))
    (hG : MemLp G 2 (volume.restrict (interiorBox n R))) (heq : WeakEquation R A Du f G) :
    (∫ x in interiorBox n s,
      inner ℝ (A (x + h • EuclideanSpace.single a 1) (principal η (EuclideanSpace.single a 1) h Du x) +
        commutator η (EuclideanSpace.single a 1) h A Du x)
        (principal η (EuclideanSpace.single a 1) h Du x + edge η (EuclideanSpace.single a 1) h u x)) =
      -(∫ x in wholeSpace n, (interiorBox n R).indicator f x *
        raw (EuclideanSpace.single a 1) (-h) (InteriorDifference.value s η a h u) x) +
      ∫ x in interiorBox n s, inner ℝ (raw (EuclideanSpace.single a 1) h G x)
        (testGradient η (EuclideanSpace.single a 1) h u Du x) := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  have hshift := interiorBox_shift hs hsmall a
  have hd : InteriorDifference.derivative s η a h u Du =
      (interiorBox n s).indicator (testGradient η (EuclideanSpace.single a 1) h u Du) := by
    unfold InteriorDifference.derivative
    congr 1
    funext x
    exact (testGradient_eq η _ h u Du x).symm
  have he := discrete_identity hs hsmall η hη a hu hflux hG heq
  rw [hd, integral_inner_indicator (interiorBox_open n s).measurableSet (interiorBox_subset_wholeSpace hs),
    integral_inner_indicator (interiorBox_open n s).measurableSet (interiorBox_subset_wholeSpace hs)] at he
  convert he using 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (interiorBox_open n s).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (hshift hx)]
    exact (energy_identity η _ h A u Du x).symm
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (interiorBox_open n s).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (hshift hx)]

end HotSpots.InteriorPDE
