import HotSpots.Foundations.WeakTranslation

/-! Translation of the unchanged weak Neumann and signed-ratio predicates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Translation
variable {d : ℕ}

theorem domain_neg (a : Space d) (D : Set (Space d)) : domain (-a) (domain a D) = D := by
  ext x
  simp [domain]

theorem eigen_translate (a : Space d) {D : Set (Space d)} {μ : ℝ} {f : Space d → ℝ}
    (hf : IsNeumannEigenfunction D μ f) :
    IsNeumannEigenfunction (domain a D) μ (fun x => f (x + a)) := by
  obtain ⟨hpos, G, hG, hw⟩ := hf
  refine ⟨?_, (fun x => G (x + a)), hG.translate a, ?_⟩
  · rwa [integral a D (fun x => f x ^ 2)]
  · intro v V hv
    let v0 := fun y => v (y - a)
    let V0 := fun y => V (y - a)
    have hv0 : HasH1Gradient D v0 V0 := by
      simpa only [domain_neg, v0, V0, sub_eq_add_neg] using hv.translate (-a)
    have hh := hw v0 V0 hv0
    calc
      _ = ∫ y in D, inner ℝ (G y) (V0 y) := by
        simpa only [V0, add_sub_cancel_right] using integral a D (fun y => inner ℝ (G y) (V0 y))
      _ = μ * ∫ y in D, f y * v0 y := hh
      _ = _ := by
        congr 1
        symm
        simpa only [v0, add_sub_cancel_right] using integral a D (fun y => f y * v0 y)

theorem eigen_translate_iff (a : Space d) {D : Set (Space d)} {μ : ℝ} {f : Space d → ℝ} :
    IsNeumannEigenfunction (domain a D) μ (fun x => f (x + a)) ↔ IsNeumannEigenfunction D μ f := by
  constructor
  · intro h
    simpa only [domain_neg, neg_add_cancel_right] using eigen_translate (-a) h
  · exact eigen_translate a

theorem first_translate (a : Space d) {D : Set (Space d)} {μ : ℝ} {f : Space d → ℝ}
    (hf : IsFirstNeumannEigenfunction D μ f) :
    IsFirstNeumannEigenfunction (domain a D) μ (fun x => f (x + a)) := by
  refine ⟨hf.1, eigen_translate a hf.2.1, ?_⟩
  intro ν v hν hv
  have hv0 : IsNeumannEigenfunction D ν (fun y => v (y - a)) := by
    simpa only [domain_neg, sub_eq_add_neg] using eigen_translate (-a) hv
  exact hf.2.2 _ _ hν hv0

theorem continuousOn_closure (a : Space d) {D : Set (Space d)} {f : Space d → ℝ}
    (hf : ContinuousOn f (closure D)) :
    ContinuousOn (fun x => f (x + a)) (closure (domain a D)) := by
  have he : closure (domain a D) = (Homeomorph.addRight a) ⁻¹' closure D :=
    ((Homeomorph.addRight a).preimage_closure D).symm
  rw [he]
  exact hf.comp (continuous_id.add_const a).continuousOn (fun _ hx => hx)

theorem maxOn_frontier (a : Space d) (D : Set (Space d)) (f : Space d → ℝ) :
    maxOn (frontier (domain a D)) (fun x => f (x + a)) = maxOn (frontier D) f := by
  have he : frontier (domain a D) = (Homeomorph.addRight a) ⁻¹' frontier D :=
    ((Homeomorph.addRight a).preimage_frontier D).symm
  rw [maxOn, maxOn, he]
  congr 1
  exact (Set.image_comp f (Homeomorph.addRight a) _).trans
    (congrArg (fun S => f '' S) (Set.image_preimage_eq _ (Homeomorph.addRight a).surjective))

theorem maxOn_closure (a : Space d) (D : Set (Space d)) (f : Space d → ℝ) :
    maxOn (closure (domain a D)) (fun x => f (x + a)) = maxOn (closure D) f := by
  have he : closure (domain a D) = (Homeomorph.addRight a) ⁻¹' closure D :=
    ((Homeomorph.addRight a).preimage_closure D).symm
  rw [maxOn, maxOn, he]
  congr 1
  exact (Set.image_comp f (Homeomorph.addRight a) _).trans
    (congrArg (fun S => f '' S) (Set.image_preimage_eq _ (Homeomorph.addRight a).surjective))

theorem HS_translate (a : Space d) (D : Set (Space d)) (f : Space d → ℝ) :
    HS (domain a D) (fun x => f (x + a)) = HS D f := by
  rw [HS, HS, maxOn_closure, maxOn_frontier]

end HotSpots.Translation
