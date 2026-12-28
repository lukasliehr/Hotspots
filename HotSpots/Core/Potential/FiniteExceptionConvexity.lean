import HotSpots.Core.Potential.CoreCutoffBounds
import Mathlib.Analysis.Convex.Deriv

/-! Continuous derivatives can be ordered across a finite set of exceptional parameters. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots

theorem le_of_deriv_nonneg_off_finset (s : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ s → DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ Ioo a b, x ∉ s → 0 ≤ deriv f x) : f a ≤ f b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have hm : MonotoneOn f (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (by rw [interior_Icc]; intro x hx; exact (hd x hx (by simp)).differentiableWithinAt)
      (by simpa only [interior_Icc] using fun x hx => hp x hx (by simp))
    exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  | @insert c s hcs ih =>
    by_cases hca : a < c
    · by_cases hcb : c < b
      · have hac : f a ≤ f c := ih hca.le
          (hc.mono (Icc_subset_Icc le_rfl hcb.le))
          (fun x hx hxs => hd x ⟨hx.1, hx.2.trans hcb⟩
            (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_lt hx.2, hxs⟩))
          (fun x hx hxs => hp x ⟨hx.1, hx.2.trans hcb⟩
            (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_lt hx.2, hxs⟩))
        have hcb' : f c ≤ f b := ih hcb.le
          (hc.mono (Icc_subset_Icc hca.le le_rfl))
          (fun x hx hxs => hd x ⟨hca.trans hx.1, hx.2⟩
            (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_gt hx.1, hxs⟩))
          (fun x hx hxs => hp x ⟨hca.trans hx.1, hx.2⟩
            (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_gt hx.1, hxs⟩))
        exact hac.trans hcb'
      · apply ih hab hc
        · intro x hx hxs
          apply hd x hx
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_lt (hx.2.trans_le (le_of_not_gt hcb)), hxs⟩
        · intro x hx hxs
          apply hp x hx
          simp only [Finset.mem_insert, not_or]
          exact ⟨ne_of_lt (hx.2.trans_le (le_of_not_gt hcb)), hxs⟩
    · apply ih hab hc
      · intro x hx hxs
        apply hd x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨ne_of_gt ((le_of_not_gt hca).trans_lt hx.1), hxs⟩
      · intro x hx hxs
        apply hp x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨ne_of_gt ((le_of_not_gt hca).trans_lt hx.1), hxs⟩

theorem monotoneOn_of_deriv_nonneg_off_finset {D : Set ℝ} (hD : Convex ℝ D)
    (s : Finset ℝ) {f : ℝ → ℝ} (hc : ContinuousOn f D)
    (hd : ∀ x ∈ D, x ∉ s → DifferentiableAt ℝ f x)
    (hp : ∀ x ∈ D, x ∉ s → 0 ≤ deriv f x) : MonotoneOn f D := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ D := hD.ordConnected.out ha hb
  exact le_of_deriv_nonneg_off_finset s hab (hc.mono hsub)
    (fun x hx hs => hd x (hsub ⟨hx.1.le, hx.2.le⟩) hs)
    (fun x hx hs => hp x (hsub ⟨hx.1.le, hx.2.le⟩) hs)

theorem convexOn_of_second_nonneg_off_finset {D : Set ℝ} (hD : Convex ℝ D)
    (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hd : ∀ x ∈ D, x ∉ s → DifferentiableAt ℝ (deriv f) x)
    (hp : ∀ x ∈ D, x ∉ s → 0 ≤ deriv (deriv f) x) : ConvexOn ℝ D f := by
  have hm := monotoneOn_of_deriv_nonneg_off_finset hD s hf.continuous_deriv_one.continuousOn hd hp
  exact (hm.mono interior_subset).convexOn_of_deriv hD hf.continuous.continuousOn
    ((hf.differentiable one_ne_zero).differentiableOn)

end HotSpots
