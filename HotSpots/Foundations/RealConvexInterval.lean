import HotSpots.Foundations.IntervalMixedSpace
import HotSpots.Foundations.WeakTranslation

/-! Classification of bounded open connected real sets and translation
of every one-dimensional convex domain to a zero-based interval. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace HotSpots

theorem bounded_open_connected_eq_Ioo {I : Set ℝ} (ho : IsOpen I)
    (hb : Bornology.IsBounded I) (hc : IsConnected I) :
    ∃ a b : ℝ, a < b ∧ I = Ioo a b := by
  have hsub : I ⊆ Ioo (sInf I) (sSup I) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hx
    have hl : x - ε / 2 ∈ I := hball (by
      rw [mem_ball, Real.dist_eq]
      rw [abs_of_nonpos (by linarith : x - ε / 2 - x ≤ 0)]
      linarith)
    have hr : x + ε / 2 ∈ I := hball (by
      rw [mem_ball, Real.dist_eq]
      rw [abs_of_nonneg (by linarith : 0 ≤ x + ε / 2 - x)]
      linarith)
    have hl' := csInf_le hb.bddBelow hl
    have hr' := le_csSup hb.bddAbove hr
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ := hc.nonempty
  exact ⟨sInf I, sSup I, (hsub hx).1.trans (hsub hx).2,
    hsub.antisymm (hc.Ioo_csInf_csSup_subset hb.bddBelow hb.bddAbove)⟩

theorem one_domain_translate_interval {D : Set (Space 1)} (hD : IsBoundedConvexDomain D) :
    ∃ a b : ℝ, a < b ∧ Translation.domain (RealLine.point a) D = Interval.domain (b - a) := by
  let I := RealLine.coordinate '' D
  have ho : IsOpen I := RealLine.coordinate.toHomeomorph.isOpenMap _ hD.2.1
  have hb : Bornology.IsBounded I := RealLine.coordinate.lipschitz.isBounded_image hD.2.2.1
  have hc : IsConnected I := (hD.2.2.2.isConnected hD.1).image _ RealLine.coordinate.continuous.continuousOn
  obtain ⟨a, b, hab, he⟩ := bounded_open_connected_eq_Ioo ho hb hc
  have hD' : D = RealLine.coordinate ⁻¹' Ioo a b := by
    rw [← he]
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      exact RealLine.coordinate.injective heq ▸ hy
  refine ⟨a, b, hab, ?_⟩
  rw [hD']
  ext x
  simp only [Translation.domain, Interval.domain, mem_preimage, map_add,
    RealLine.coordinate_point, mem_Ioo]
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

end HotSpots
