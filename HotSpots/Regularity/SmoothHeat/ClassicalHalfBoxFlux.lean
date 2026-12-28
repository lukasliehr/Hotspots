import HotSpots.Regularity.SmoothHeat.HalfBoxFaceTest

/-! The actual full-box-supported weak identity forces the continuous
physical normal flux to vanish, by rectangular integration and test separation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Rectangles
variable {n : ℕ} {R : ℝ} {V : Space (n + 1) → Space (n + 1)}
  {f : Space (n + 1) → ℝ}

theorem halfBox_physical_integral_zero (hR : 0 < R) (hV : ContDiff ℝ 1 V)
    (hf : Continuous f)
    (he : ∀ φ : Sobolev.Test (fullBox (n + 1) R),
      (∫ x in halfBox n R, inner ℝ (V x) (gradient φ x)) =
        ∫ x in halfBox n R, f x * φ x)
    (φ : Sobolev.Test (fullBox (n + 1) R)) :
    (∫ y in fullBox n R, V (physicalFace n y) (Fin.last n) * φ (physicalFace n y)) = 0 := by
  have hsub : halfBox n R ⊆ fullBox (n + 1) R := by
    rw [halfBox_eq_halfSpace_inter hR]
    exact inter_subset_right
  have hd := coordinateDivergence_eq_neg (halfBox_open n R) (halfBox_bounded n R) hV hf
    (fun ψ => he ⟨ψ, ψ.smooth, ψ.compact, ψ.supported.trans hsub⟩)
  have hI : (∫ x in halfBox n R, coordinateDivergence V x * φ x) =
      -(∫ x in halfBox n R, f x * φ x) := by
    calc
      _ = ∫ x in halfBox n R, -(f x * φ x) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (halfBox_open n R).measurableSet] with x hx
        rw [hd x hx, neg_mul]
      _ = _ := integral_neg _
  have hg := halfBox_divergence_green hR hV φ
  rw [hI, he φ] at hg
  linarith

theorem halfBox_physical_flux_zero (hR : 0 < R) (hV : ContDiff ℝ 1 V)
    (hf : Continuous f)
    (he : ∀ φ : Sobolev.Test (fullBox (n + 1) R),
      (∫ x in halfBox n R, inner ℝ (V x) (gradient φ x)) =
        ∫ x in halfBox n R, f x * φ x) :
    ∀ y ∈ fullBox n R, V (physicalFace n y) (Fin.last n) = 0 := by
  have hc : Continuous (fun y => V (physicalFace n y) (Fin.last n)) :=
    (coordinate_component_contDiff hV (Fin.last n)).continuous.comp (physicalFace_continuous n)
  have hm := bounded_continuous_memLp (box_open (fun _ : Fin n => -R) (fun _ => R))
    (box_bounded _ _) hc.continuousOn
  apply continuous_zero_of_test_integrals (box_open _ _) hm hc.continuousOn
  intro φ
  obtain ⟨ψ, hψ⟩ := exists_physicalFace_test hR φ
  simpa only [hψ, fullBox] using! halfBox_physical_integral_zero hR hV hf he ψ

theorem halfBox_flux_zero_at_origin (hR : 0 < R) (hV : ContDiff ℝ 1 V)
    (hf : Continuous f)
    (he : ∀ φ : Sobolev.Test (fullBox (n + 1) R),
      (∫ x in halfBox n R, inner ℝ (V x) (gradient φ x)) =
        ∫ x in halfBox n R, f x * φ x) : V 0 (Fin.last n) = 0 := by
  have h0 : (0 : Space n) ∈ fullBox n R := fun _ => ⟨neg_neg_of_pos hR, hR⟩
  simpa only [physicalFace, Prod.mk_zero_zero, map_zero] using
    halfBox_physical_flux_zero hR hV hf he 0 h0

end HotSpots.Rectangles
