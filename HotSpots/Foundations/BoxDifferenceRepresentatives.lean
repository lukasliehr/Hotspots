import HotSpots.Foundations.HalfBoxDifference

/-! The L2 quotient classes equal the literal translated representatives on
smaller boxes. Both endpoints stay inside the original domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ} {lo hi lo' hi' : Fin (n + 1) → ℝ} {h : ℝ}

theorem box_shift (a : Fin (n + 1))
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i)
    (hlh : lo a + |h| ≤ lo' a) (huh : hi' a + |h| ≤ hi a) :
    MapsTo (fun x => x + h • EuclideanSpace.single a 1) (box lo' hi') (box lo hi) := by
  intro x hx i
  by_cases hia : i = a
  · subst i
    have he : (x + h • EuclideanSpace.single a 1 : Space (n + 1)) a = x a + h := by simp
    rw [he]
    exact ⟨by linarith [(hx a).1, neg_abs_le h], by linarith [(hx a).2, le_abs_self h]⟩
  · have he : (x + h • EuclideanSpace.single a 1 : Space (n + 1)) i = x i := by simp [hia, Ne.symm hia]
    rw [he]
    exact box_subset hl hu hx i

theorem box_difference_ae (f : Lp ℝ 2 (volume.restrict (box lo hi))) (a : Fin (n + 1))
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i)
    (hlh : lo a + |h| ≤ lo' a) (huh : hi' a + |h| ≤ hi a) :
    L2Translation.domainDifference (box lo' hi') (box_open lo hi).measurableSet f
      (EuclideanSpace.single a 1) h =ᵐ[volume.restrict (box lo' hi')]
      (fun x => (f (x + h • EuclideanSpace.single a 1) - f x) / h) :=
  L2Translation.domainDifference_ae _ _ f _ h (box_subset hl hu) (box_shift a hl hu hlh huh)

theorem halfBox_difference_ae {r R : ℝ} (hsmall : r + |h| < R)
    (f : Lp ℝ 2 (volume.restrict (halfBox n R))) (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    L2Translation.domainDifference (halfBox n r) (halfBox_open n R).measurableSet f
      (EuclideanSpace.single a 1) h =ᵐ[volume.restrict (halfBox n r)]
      (fun x => (f (x + h • EuclideanSpace.single a 1) - f x) / h) := by
  have hrR : r ≤ R := by linarith [abs_nonneg h]
  apply box_difference_ae f a (halfLower_antitone hrR) (fun _ => hrR)
  · simp only [halfLower, if_neg ha]
    linarith
  · exact hsmall.le

end HotSpots.Rectangles
