import HotSpots.Regularity.BoundaryH2.WeakPartialH1MultiplierTest
import HotSpots.Regularity.DifferenceQuotients.WeakSupportLocality
import HotSpots.Sobolev.Approximation.MollificationCutoff

/-! Weak partials admit all actual H1 tests supported strictly inside the
domain. A cutoff removes the smooth-test restriction without boundary terms. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D F : Set (Space d)} {v : Space d} {f g q : Space d → ℝ}
  {Q : Space d → Space d}

theorem compact_h1_test (h : HasWeakPartial D v f g)
    (hD : IsBoundedConvexDomain D) (hF : IsCompact F) (hFD : F ⊆ D)
    (hq : HasH1Gradient D q Q)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → q x = 0) :
    (∫ x in D, q x * g x) + (∫ x in D, inner ℝ (Q x) (f x • v)) = 0 := by
  obtain ⟨χ,hχ,hcχ,hsχ,_,δ,hδ,hone⟩ :=
    Mollification.exists_compact_cutoff hF hD.2.1 hD.2.2.1 hFD
  let φ : Sobolev.Test D := ⟨χ,hχ,hcχ,hsχ⟩
  have hnear (x : Space d) (hx : x ∈ F) : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    exact hone y (mem_cthickening_of_dist_le y x δ F hx hy.le)
  have hvalue (x : Space d) (hx : x ∈ F) : φ x = 1 := (hnear x hx).eq_of_nhds
  have hderiv (x : Space d) (hx : x ∈ F) : fderiv ℝ φ x = 0 := by
    change fderiv ℝ χ x = 0
    rw [(hnear x hx).fderiv_eq]
    simp
  have hQ := hq.gradient_zero_off_support hD.2.1 hF.isClosed hz
  have hleft : (∫ x in D, q x * (f x * fderiv ℝ φ x v + g x * φ x)) =
      ∫ x in D, q x * g x := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases hxF : x ∈ F
    · rw [hvalue x hxF,hderiv x hxF]
      simp
    · rw [hx hxF,zero_mul,zero_mul]
  have hright : (∫ x in D, inner ℝ (Q x) ((f x * φ x) • v)) =
      ∫ x in D, inner ℝ (Q x) (f x • v) := by
    apply integral_congr_ae
    filter_upwards [hQ] with x hx
    by_cases hxF : x ∈ F
    · rw [hvalue x hxF,mul_one]
    · rw [hx hxF,inner_zero_left,inner_zero_left]
  have he := h.h1_multiplier_test hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hq φ
  rwa [hleft,hright] at he

end HotSpots.HasWeakPartial

