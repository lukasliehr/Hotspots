import HotSpots.Regularity.Extension.WeakPartialSupport
import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Compactly supported weak derivative pairs extend by zero across artificial
faces. The proof inserts an actual compact cutoff in every weak test. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {U K : Set (Space d)} {v : Space d} {f g : Space d → ℝ}

theorem extend_compact (hf : HasWeakPartial U v f g) (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hz : ∀ᵐ x ∂volume.restrict U, x ∉ K → f x = 0) :
    HasWeakPartial univ v (U.indicator f) (U.indicator g) := by
  have hgz := hf.zero_off_support hU hK.isClosed hz
  have hfm : MemLp (U.indicator f) 2 (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hU.measurableSet).mpr hf.1
  have hgm : MemLp (U.indicator g) 2 (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hU.measurableSet).mpr hf.2.1
  obtain ⟨χ, hχ, hcχ, hsχ, _, δ, hδ, hone⟩ := Mollification.exists_compact_cutoff hK hU hbU hKU
  have hnear (x : Space d) (hx : x ∈ K) : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    exact hone y (mem_cthickening_of_dist_le y x δ K hx (le_of_lt hy))
  have hχone (x : Space d) (hx : x ∈ K) : χ x = 1 := (hnear x hx).eq_of_nhds
  have hχder (x : Space d) (hx : x ∈ K) : fderiv ℝ χ x = 0 := by
    rw [(hnear x hx).fderiv_eq]
    simp
  refine ⟨hfm, hgm, fun ψ => ?_⟩
  let φ : Sobolev.Test U := ⟨χ * (ψ : Space d → ℝ), hχ.mul ψ.smooth, ψ.compact.mul_left,
    tsupport_mul_subset_left.trans hsχ⟩
  have hφder (x : Space d) (hx : x ∈ K) : fderiv ℝ φ x v = fderiv ℝ ψ x v := by
    change fderiv ℝ (χ * (ψ : Space d → ℝ)) x v = _
    rw [fderiv_mul (hχ.differentiable (by simp) x) (ψ.smooth.differentiable (by simp) x), hχder x hx]
    simp [hχone x hx]
  have htest : (∫ x in U, f x * fderiv ℝ ψ x v) = -(∫ x in U, g x * ψ x) := by
    convert hf.2.2 φ using 1
    · apply integral_congr_ae
      filter_upwards [hz] with x hx
      by_cases hmem : x ∈ K
      · rw [hφder x hmem]
      · rw [hx hmem]
        simp
    · congr 1
      apply integral_congr_ae
      filter_upwards [hgz] with x hx
      by_cases hmem : x ∈ K
      · change g x * ψ x = g x * (χ x * ψ x)
        rw [hχone x hmem, one_mul]
      · rw [hx hmem]
        simp
  have hind (F H : Space d → ℝ) : (∫ x in univ, U.indicator F x * H x) = ∫ x in U, F x * H x := by
    rw [Measure.restrict_univ]
    calc
      _ = ∫ x, U.indicator (fun y => F y * H y) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ U <;> simp [hx]
      _ = _ := integral_indicator hU.measurableSet
  rw [hind, hind]
  exact htest

end HotSpots.HasWeakPartial
