import HotSpots.Heat.Approximation.SmoothConvexSublevels
import HotSpots.Heat.Approximation.ConvexCenteredDomain

/-! Translation back to the original convex domain preserves the canonical
defining functions and every exhaustion property. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped NNReal Topology ContDiff

namespace HotSpots.ConvexExhaustion

variable {d : ℕ} (D : Set (Space d)) (a : Space d) {r : ℝ≥0} (hr : 0 < r)

def translatedDefining (j : ℕ) (x : Space d) : ℝ := defining (centered D a) hr j (x - a)

def translatedDomain (j : ℕ) : Set (Space d) := {x | translatedDefining D a hr j x < level j}

theorem translatedDomain_preimage (j : ℕ) :
    translatedDomain D a hr j = (Homeomorph.addRight (-a)) ⁻¹' domain (centered D a) hr j := by
  ext x
  change defining (centered D a) hr j (x - a) < level j ↔ defining (centered D a) hr j (x + -a) < level j
  rw [sub_eq_add_neg]

variable (ho : IsOpen (centered D a)) (hc : Convex ℝ (centered D a))
  (hi : ball (0 : Space d) r ⊆ centered D a)
include hc hi

theorem translated_smooth (j : ℕ) : ContDiff ℝ ∞ (translatedDefining D a hr j) :=
  (defining_smooth (centered D a) hr hc hi j).comp (contDiff_id.sub contDiff_const)

theorem translated_convex (j : ℕ) : ConvexOn ℝ univ (translatedDefining D a hr j) := by
  have h := (defining_convex (centered D a) hr hc hi j).translate_left (-a)
  change ConvexOn ℝ univ (fun x : Space d => defining (centered D a) hr j (x - a))
  simpa only [preimage_univ, Function.comp_def, sub_eq_add_neg] using h

theorem translated_gradient (j : ℕ) (x : Space d) :
    gradient (translatedDefining D a hr j) x = gradient (defining (centered D a) hr j) (x - a) := by
  change (InnerProductSpace.toDual ℝ (Space d)).symm
    (fderiv ℝ (fun y => defining (centered D a) hr j (y - a)) x) = _
  rw [fderiv_comp_sub]
  rfl

theorem translated_regular (j : ℕ) {x : Space d} (hx : translatedDefining D a hr j x = level j) :
    gradient (translatedDefining D a hr j) x ≠ 0 := by
  rw [translated_gradient D a hr hc hi]
  exact defining_gradient_nonzero (centered D a) hr hc hi j hx

theorem translated_open (j : ℕ) : IsOpen (translatedDomain D a hr j) :=
  isOpen_lt (translated_smooth D a hr hc hi j).continuous continuous_const

theorem translated_domain_convex (j : ℕ) : Convex ℝ (translatedDomain D a hr j) := by
  simpa only [translatedDomain, mem_univ, true_and] using (translated_convex D a hr hc hi j).convex_lt (level j)

theorem translated_nonempty (j : ℕ) : (translatedDomain D a hr j).Nonempty := by
  refine ⟨a, ?_⟩
  change defining (centered D a) hr j (a - a) < level j
  rw [sub_self]
  exact defining_zero_lt (centered D a) hr hc hi j

theorem translated_closure (j : ℕ) :
    closure (translatedDomain D a hr j) = {x | translatedDefining D a hr j x ≤ level j} := by
  rw [translatedDomain_preimage, ← Homeomorph.preimage_closure, domain_closure _ _ hc hi]
  ext x
  change defining (centered D a) hr j (x + -a) ≤ level j ↔ defining (centered D a) hr j (x - a) ≤ level j
  rw [sub_eq_add_neg]

theorem translated_frontier (j : ℕ) :
    frontier (translatedDomain D a hr j) = {x | translatedDefining D a hr j x = level j} := by
  rw [translatedDomain_preimage, ← Homeomorph.preimage_frontier, domain_frontier _ _ hc hi]
  ext x
  change defining (centered D a) hr j (x + -a) = level j ↔ defining (centered D a) hr j (x - a) = level j
  rw [sub_eq_add_neg]

include ho in
theorem translated_closure_subset (j : ℕ) : closure (translatedDomain D a hr j) ⊆ D := by
  intro x hx
  rw [translatedDomain_preimage, ← Homeomorph.preimage_closure] at hx
  have h := closure_subset (centered D a) hr hc hi ho j hx
  change (x + -a) + a ∈ D at h
  simpa only [neg_add_cancel_right] using h

theorem translated_closure_compact {R : ℝ} (hR : 0 < R)
    (hout : centered D a ⊆ closedBall 0 R) (j : ℕ) : IsCompact (closure (translatedDomain D a hr j)) := by
  rw [translatedDomain_preimage, ← Homeomorph.preimage_closure]
  exact (Homeomorph.addRight (-a)).isCompact_preimage.mpr (closure_compact (centered D a) hr hc hi hR hout j)

include ho in
theorem translated_eventually_contains {R : ℝ} (hR : 0 < R)
    (hout : centered D a ⊆ closedBall 0 R) {S : Set (Space d)} (hS : IsCompact S) (hSD : S ⊆ D) :
    ∀ᶠ j in atTop, S ⊆ translatedDomain D a hr j := by
  have hs : IsCompact ((fun x : Space d => x - a) '' S) := hS.image (continuous_id.sub continuous_const)
  have hsub : ((fun x : Space d => x - a) '' S) ⊆ centered D a := by
    rintro _ ⟨x, hx, rfl⟩
    change x - a + a ∈ D
    simpa only [sub_add_cancel] using hSD hx
  filter_upwards [eventually_contains_compact (centered D a) hr hc hi ho hR hout hs hsub] with j hj
  intro x hx
  exact hj (mem_image_of_mem _ hx)

end HotSpots.ConvexExhaustion
