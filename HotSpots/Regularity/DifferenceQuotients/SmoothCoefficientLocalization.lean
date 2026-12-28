import HotSpots.Regularity.DifferenceQuotients.FiniteWeakCutoff
import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Every global smooth coefficient agrees with a compact smooth coefficient
on a bounded coordinate domain. This supplies all finite product rules there. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace HotSpots.SmoothCutoff
variable {d : ℕ} {D : Set (Space d)}

theorem exists_coefficient (hb : Bornology.IsBounded D) {η : Space d → ℝ}
    (hη : ContDiff ℝ ∞ η) : ∃ ζ : Coefficient d, ∀ x ∈ D, ζ x = η x := by
  obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : Space d)
  have hK : IsCompact (closure D) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨χ, hχ, hcχ, _, _, δ, hδ, hone⟩ :=
    Mollification.exists_compact_cutoff hK isOpen_ball isBounded_ball hR
  refine ⟨⟨χ * η, hχ.mul hη, hcχ.mul_right, subset_univ _⟩, ?_⟩
  intro x hx
  change χ x * η x = η x
  rw [hone x ((self_subset_cthickening (δ := δ) (closure D)) (subset_closure hx)), one_mul]

theorem hasOrder_mul_of_ae (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {η : Space d → ℝ} (hη : ContDiff ℝ ∞ η) {m : ℕ}
    {f F : WeakPartial.Scalar D} (hf : WeakArray.HasOrder D m f)
    (hF : F =ᵐ[volume.restrict D] (fun x => η x * f x)) : WeakArray.HasOrder D m F := by
  obtain ⟨ζ, hζ⟩ := exists_coefficient hb hη
  have he : F = multiply D ζ f := by
    apply Lp.ext
    filter_upwards [hF, multiply_ae ζ f, ae_restrict_mem ho.measurableSet] with x hx hy hz
    rw [hx, hy, hζ x hz]
  rw [he]
  exact hasOrder_multiply ho ζ f hf

end HotSpots.SmoothCutoff
