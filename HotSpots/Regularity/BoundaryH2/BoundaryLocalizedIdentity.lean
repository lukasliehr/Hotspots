import HotSpots.Regularity.BoundaryH2.BoundaryEnergyFields

/-! The half-space difference identity localized to the interior support of
the cutoff, with the shifted principal coefficient written explicitly. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles WeakDifference BoundaryEnergy
variable {n : ℕ} {s R h : ℝ}

theorem integral_inner_indicator {d : ℕ} {D H : Set (Space d)} (hD : MeasurableSet D)
    (hDH : D ⊆ H) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : Space d → E) :
    (∫ x in H, inner ℝ (f x) (D.indicator g x)) = ∫ x in D, inner ℝ (f x) (g x) := by
  simpa only [real_inner_comm] using integral_indicator_inner hD hDH g f

theorem raw_indicator {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (Space d)} (v : Space d) (h : ℝ) (f : Space d → E) {x : Space d}
    (hx : x ∈ D) (hy : x + h • v ∈ D) : raw v h (D.indicator f) x = raw v h f x := by
  simp only [raw, indicator_of_mem hx, indicator_of_mem hy]

theorem localized_identity (hs : 0 < s) (hsmall : s + |h| < R)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {A : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1)}
    {u f : Space (n + 1) → ℝ} {Du G : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (halfBox n R) u Du)
    (hflux : MemLp (fun x => A x (Du x)) 2 (volume.restrict (halfBox n R)))
    (hG : MemLp G 2 (volume.restrict (halfBox n R))) (heq : WeakEquation R A Du f G) :
    (∫ x in halfBox n s,
      inner ℝ (A (x + h • EuclideanSpace.single a 1) (principal η (EuclideanSpace.single a 1) h Du x) +
        commutator η (EuclideanSpace.single a 1) h A Du x)
        (principal η (EuclideanSpace.single a 1) h Du x + edge η (EuclideanSpace.single a 1) h u x)) =
      -(∫ x in halfSpace n, (halfBox n R).indicator f x *
        raw (EuclideanSpace.single a 1) (-h) (BoundaryDifference.value s η a h u) x) +
      ∫ x in halfBox n s, inner ℝ (raw (EuclideanSpace.single a 1) h G x)
        (testGradient η (EuclideanSpace.single a 1) h u Du x) := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR) (fun _ => hsR)
  have hshift := halfBox_shift hs hsmall a ha
  have hd : BoundaryDifference.derivative s η a h u Du =
      (halfBox n s).indicator (testGradient η (EuclideanSpace.single a 1) h u Du) := by
    unfold BoundaryDifference.derivative
    congr 1
    funext x
    exact (testGradient_eq η _ h u Du x).symm
  have he := discrete_identity hs hsmall η hη a ha hu hflux hG heq
  rw [hd, integral_inner_indicator (halfBox_open n s).measurableSet (halfBox_subset_halfSpace hs),
    integral_inner_indicator (halfBox_open n s).measurableSet (halfBox_subset_halfSpace hs)] at he
  convert he using 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (halfBox_open n s).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (hshift hx)]
    exact (energy_identity η _ h A u Du x).symm
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (halfBox_open n s).measurableSet] with x hx
    rw [raw_indicator _ _ _ (hsub hx) (hshift hx)]

end HotSpots.BoundaryPDE
