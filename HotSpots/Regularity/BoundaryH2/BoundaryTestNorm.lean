import HotSpots.Regularity.BoundaryH2.BoundaryEnergyFields

/-! The actual test and its gradient have norm at most X plus a fixed
cutoff constant times the original H1 gradient norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryEnergy
open Rectangles WeakDifference
variable {d n : ℕ} {D : Set (Space d)} {s R h : ℝ}

theorem testGradient_memLp (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    {u : Space d → ℝ} {Du : Space d → Space d}
    (hq : MemLp (raw v h u) 2 (volume.restrict D))
    (hz : MemLp (raw v h Du) 2 (volume.restrict D)) :
    MemLp (testGradient η v h u Du) 2 (volume.restrict D) := by
  obtain ⟨C, hb⟩ := η.compact.exists_bound_of_continuous η.smooth.continuous
  exact L2Composition.bounded_smul_memLp η.smooth.continuous.aestronglyMeasurable
    ((principal_memLp η v h hz).add (edge_memLp η v h hq)) (Eventually.of_forall hb)

theorem testGradient_size_le (η : SmoothCutoff.Coefficient d) (v : Space d) (h : ℝ)
    {u : Space d → ℝ} {Du : Space d → Space d}
    (hq : MemLp (raw v h u) 2 (volume.restrict D))
    (hz : MemLp (raw v h Du) 2 (volume.restrict D))
    (hηb : ∀ x, |η x| ≤ 1) :
    L2Raw.size (volume.restrict D) (testGradient η v h u Du) ≤
      L2Raw.size (volume.restrict D) (principal η v h Du) +
        L2Raw.size (volume.restrict D) (edge η v h u) := by
  have hp := principal_memLp η v h hz
  have he := edge_memLp η v h hq
  have hb := L2Raw.size_le_mul (hp.add he) (testGradient_memLp η v h hq hz) zero_le_one
    (Eventually.of_forall fun x => show ‖testGradient η v h u Du x‖ ≤
      1 * ‖(principal η v h Du + edge η v h u) x‖ from by
        rw [testGradient, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hηb x) (norm_nonneg _))
  rw [one_mul] at hb
  exact hb.trans (L2Raw.size_add_le hp he)

theorem derivative_eq (η : SmoothCutoff.Coefficient (n + 1)) (s h : ℝ)
    (a : Fin (n + 1)) (u : Space (n + 1) → ℝ) (Du : Space (n + 1) → Space (n + 1)) :
    BoundaryDifference.derivative s η a h u Du =
      (halfBox n s).indicator (testGradient η (EuclideanSpace.single a 1) h u Du) := by
  unfold BoundaryDifference.derivative
  congr 1
  funext x
  exact (testGradient_eq η _ h u Du x).symm

theorem derivative_size_le (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    (η : SmoothCutoff.Coefficient (n + 1)) (hηb : ∀ x, |η x| ≤ 1)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {u : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (halfBox n R) u Du)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖gradient η x‖ ≤ C) :
    L2Raw.size (volume.restrict (halfSpace n)) (BoundaryDifference.derivative s η a h u Du) ≤
      L2Raw.size (volume.restrict (halfBox n s)) (principal η (EuclideanSpace.single a 1) h Du) +
        (2 * C) * L2Raw.size (volume.restrict (halfBox n R)) Du := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR) (fun _ => hsR)
  have hshift := halfBox_shift hs hsmall a ha
  have hq := raw_memLp_on (EuclideanSpace.single a 1) h hsub hshift hu.1
  have hz := raw_memLp_on (EuclideanSpace.single a 1) h hsub hshift hu.2.1
  rw [derivative_eq, L2Raw.indicator_size (halfBox_open n s).measurableSet
    (halfBox_subset_halfSpace hs) (testGradient_memLp η _ h hq hz)]
  have he := (edge_size_le η _ h hq hC hb).trans
    (mul_le_mul_of_nonneg_left (halfBox_raw_size_le hs hsmall hh hu a ha) (by positivity))
  have ht := testGradient_size_le η _ h hq hz hηb
  linarith

theorem test_size_le (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    (η : SmoothCutoff.Coefficient (n + 1)) (hη : tsupport η ⊆ fullBox (n + 1) s)
    (hηb : ∀ x, |η x| ≤ 1) (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    {u : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}
    (hu : HasH1Gradient (halfBox n R) u Du)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖gradient η x‖ ≤ C) :
    L2Raw.size (volume.restrict (halfSpace n))
      (raw (EuclideanSpace.single a 1) (-h) (BoundaryDifference.value s η a h u)) ≤
      L2Raw.size (volume.restrict (halfBox n s)) (principal η (EuclideanSpace.single a 1) h Du) +
        (2 * C) * L2Raw.size (volume.restrict (halfBox n R)) Du := by
  have hv := BoundaryDifference.value_weak hs hsmall η hη a ha hu
  have hz : ∀ᵐ x ∂volume.restrict (halfSpace n), x ∉ fullBox (n + 1) s →
      BoundaryDifference.value s η a h u x = 0 := Eventually.of_forall fun x hx =>
    BoundaryDifference.value_support η a h s u x (fun he => hx (hη he))
  exact (halfSpace_raw_size_le hs (neg_ne_zero.mpr hh) hv hz a ha).trans
    (derivative_size_le hs hsmall hh η hηb a ha hu hC hb)

end HotSpots.BoundaryEnergy
