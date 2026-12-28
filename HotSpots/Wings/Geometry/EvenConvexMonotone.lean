import HotSpots.Wings.Geometry.QuadraticPerspective

/-! An even convex function is nondecreasing on the nonnegative axis. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots

theorem even_convex_monotone {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (he : ∀ x, f (-x) = f x) :
    MonotoneOn f (Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by linarith
    simp only [ha0, hb0, le_refl]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    let t := (a + b) / (2 * b)
    have ht : 0 ≤ t := div_nonneg (add_nonneg ha hb) (by positivity)
    have ht1 : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr (by linarith)
    have hcomb : t * b + (1 - t) * (-b) = a := by
      dsimp [t]
      field_simp
      ring
    have h := hf.2 (mem_univ b) (mem_univ (-b)) ht (sub_nonneg.mpr ht1)
      (by ring : t + (1 - t) = 1)
    simp only [smul_eq_mul, hcomb, he] at h
    nlinarith

namespace Wing

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {E : ℝ × F → ℝ}

theorem convex_fiber (hE : ConvexOn ℝ univ E) (y : F) : ConvexOn ℝ univ (fun x => E (x, y)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ a b ha hb hab
  have hcomb : a • (x, y) + b • (z, y) = (a * x + b * z, y) := by
    apply Prod.ext
    · rfl
    · change a • y + b • y = y
      rw [← add_smul, hab, one_smul]
  simpa only [hcomb, smul_eq_mul] using hE.2 (mem_univ (x, y)) (mem_univ (z, y)) ha hb hab

theorem even_fiber_monotone (hE : ConvexOn ℝ univ E) (he : ∀ x y, E (-x, y) = E (x, y)) (y : F) :
    MonotoneOn (fun x => E (x, y)) (Ici 0) :=
  even_convex_monotone (convex_fiber hE y) (fun x => he x y)

end Wing
end HotSpots
