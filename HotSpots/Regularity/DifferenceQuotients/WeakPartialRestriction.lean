import HotSpots.Regularity.DifferenceQuotients.WeakPartial

/-! Single weak derivatives restrict, agree on overlaps, and are determined by
compact interior tests on an exhaustion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D U V : Set (Space d)} {v : Space d} {f g G : Space d → ℝ}

theorem restrict (hf : HasWeakPartial D v f g) (hUD : U ⊆ D) : HasWeakPartial U v f g := by
  refine ⟨hf.1.mono_measure (Measure.restrict_mono_set volume hUD),
    hf.2.1.mono_measure (Measure.restrict_mono_set volume hUD), fun φ => ?_⟩
  have hl (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, f x * fderiv ℝ φ x v) = ∫ x, f x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (hS hh))]
    simp
  have hr (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, g x * φ x) = ∫ x, g x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hS hh)), mul_zero]
  rw [hl U φ.supported, hr U φ.supported, ← hl D (φ.supported.trans hUD),
    ← hr D (φ.supported.trans hUD)]
  exact hf.2.2 ⟨φ, φ.smooth, φ.compact, φ.supported.trans hUD⟩

theorem agree_on_overlap (hf : HasWeakPartial D v f g) (hF : HasWeakPartial U v f G)
    (ho : IsOpen V) (hVD : V ⊆ D) (hVU : V ⊆ U) : g =ᵐ[volume.restrict V] G :=
  (hf.restrict hVD).unique (hF.restrict hVU) ho

end HotSpots.HasWeakPartial
