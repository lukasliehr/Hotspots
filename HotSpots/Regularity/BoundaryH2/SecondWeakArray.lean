import HotSpots.Regularity.DifferenceQuotients.FirstWeakArray

/-! Assemble an actual order-two weak array from its scalar, gradient
coordinates, and Hessian, retaining a bound in the existing array norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d : ℕ} {D : Set (Space d)}

def secondAmbient (f : WeakPartial.Scalar D) (g : Fin d → WeakPartial.Scalar D)
    (H : Fin d → Fin d → WeakPartial.Scalar D) : Ambient D 2 :=
  WithLp.toLp 2 (fun w : Word d 2 =>
    if h₀ : w.1.val = 0 then f
    else if h₁ : w.1.val = 1 then g (w.2 ⟨0, by omega⟩)
    else H (w.2 ⟨0, by omega⟩) (w.2 ⟨1, by omega⟩))

theorem secondAmbient_root (f : WeakPartial.Scalar D) (g : Fin d → WeakPartial.Scalar D)
    (H : Fin d → Fin d → WeakPartial.Scalar D) : secondAmbient f g H (root d 2) = f := by
  simp [secondAmbient, root]

theorem secondAmbient_mem (f : WeakPartial.Scalar D) (g : Fin d → WeakPartial.Scalar D)
    (H : Fin d → Fin d → WeakPartial.Scalar D)
    (hg : ∀ a, HasWeakPartial D (EuclideanSpace.single a 1) f (g a))
    (hH : ∀ a b, HasWeakPartial D (EuclideanSpace.single a 1) (g b) (H a b)) :
    secondAmbient f g H ∈ graph D 2 := by
  apply (mem_graph_iff _).mpr
  rintro ⟨⟨k, hk⟩, w⟩ hw a
  change k < 2 at hw
  interval_cases k
  · simpa [secondAmbient, prepend] using hg a
  · simpa [secondAmbient, prepend] using hH a (w 0)

theorem norm_le_card_bound {m : ℕ} (u : graph D m) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, ‖u.val w‖ ≤ B) : ‖u‖ ≤ (Fintype.card (Word d m) + 1 : ℕ) * B := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    (sq_le_sq₀ (norm_nonneg (u.val w)) hB).mpr (hb w))
  rw [← norm_sq] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc : (0 : ℝ) ≤ Fintype.card (Word d m) := Nat.cast_nonneg _
  have hb₂ := sq_nonneg B
  have hcb := mul_nonneg hc hb₂
  have hcc := sq_nonneg ((Fintype.card (Word d m) : ℝ) * B)
  have ht : 0 ≤ ((Fintype.card (Word d m) + 1 : ℕ) : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
  simp only [Nat.cast_add, Nat.cast_one] at ht ⊢
  nlinarith only [hs, hb₂, hcb, hcc, ht, norm_nonneg u]

theorem secondAmbient_bound (f : WeakPartial.Scalar D) (g : Fin d → WeakPartial.Scalar D)
    (H : Fin d → Fin d → WeakPartial.Scalar D) {B : ℝ}
    (hf : ‖f‖ ≤ B) (hg : ∀ a, ‖g a‖ ≤ B) (hH : ∀ a b, ‖H a b‖ ≤ B)
    (w : Word d 2) : ‖secondAmbient f g H w‖ ≤ B := by
  dsimp only [secondAmbient]
  split
  · exact hf
  · split
    · exact hg _
    · exact hH _ _

end HotSpots.WeakArray
