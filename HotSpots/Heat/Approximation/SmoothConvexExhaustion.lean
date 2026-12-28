import HotSpots.Heat.Approximation.TranslatedConvexExhaustion
import HotSpots.Heat.Approximation.RegularLevelGraph

/-! The constructed smooth convex inner exhaustion, including exact regular
level boundaries and smooth local graphs in actual normal coordinates. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped NNReal Topology ContDiff

namespace HotSpots.ConvexExhaustion

variable {d : ℕ}

structure SmoothInnerExhaustion (D : Set (Space d)) where
  q : ℕ → Space d → ℝ
  c : ℕ → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (q j)
  convex : ∀ j, ConvexOn ℝ univ (q j)
  nonempty : ∀ j, {x | q j x < c j}.Nonempty
  compact_closure : ∀ j, IsCompact (closure {x | q j x < c j})
  closure_subset : ∀ j, closure {x | q j x < c j} ⊆ D
  contains_compact : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ {x | q j x < c j}
  closure_eq : ∀ j, closure {x | q j x < c j} = {x | q j x ≤ c j}
  frontier_eq : ∀ j, frontier {x | q j x < c j} = {x | q j x = c j}
  regular : ∀ j x, q j x = c j → gradient (q j) x ≠ 0

theorem exists_canonical_smooth_exhaustion {D : Set (Space d)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty) :
    ∃ a : Space d, ∃ r : ℝ≥0, ∃ hr : 0 < r, ∃ E : SmoothInnerExhaustion D,
      E.q = translatedDefining D a hr ∧ E.c = level := by
  obtain ⟨a, r, R, hr, hrR, hKo, hKc, hi, hout⟩ := exists_centered ho hb hc hn
  have hR : 0 < R := (show (0 : ℝ) < r from hr).trans_le hrR
  let E : SmoothInnerExhaustion D :=
    { q := translatedDefining D a hr
      c := level
      smooth := translated_smooth D a hr hKc hi
      convex := translated_convex D a hr hKc hi
      nonempty := translated_nonempty D a hr hKc hi
      compact_closure := translated_closure_compact D a hr hKc hi hR hout
      closure_subset := translated_closure_subset D a hr hKo hKc hi
      contains_compact := fun S hS hSD => translated_eventually_contains D a hr hKo hKc hi hR hout hS hSD
      closure_eq := translated_closure D a hr hKc hi
      frontier_eq := translated_frontier D a hr hKc hi
      regular := fun j x hx => translated_regular D a hr hKc hi j hx }
  exact ⟨a, r, hr, E, rfl, rfl⟩

namespace SmoothInnerExhaustion

variable {D : Set (Space d)} (E : SmoothInnerExhaustion D)

def domain (j : ℕ) : Set (Space d) := {x | E.q j x < E.c j}

theorem domain_open (j : ℕ) : IsOpen (E.domain j) :=
  isOpen_lt (E.smooth j).continuous continuous_const

theorem domain_convex (j : ℕ) : Convex ℝ (E.domain j) := by
  simpa only [domain, mem_univ, true_and] using (E.convex j).convex_lt (E.c j)

theorem domain_bounded (j : ℕ) : Bornology.IsBounded (E.domain j) :=
  (E.compact_closure j).isBounded.subset subset_closure

theorem domain_isBoundedConvexDomain (j : ℕ) : IsBoundedConvexDomain (E.domain j) :=
  ⟨E.nonempty j, E.domain_open j, E.domain_bounded j, E.domain_convex j⟩

theorem local_graph (j : ℕ) (x : Space d) (hx : x ∈ frontier (E.domain j)) :
    ∃ ψ : NormalCoordinates.tangent (NormalCoordinates.unitNormal (gradient (E.q j) x)) → ℝ,
      ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ p : NormalCoordinates.tangent (NormalCoordinates.unitNormal (gradient (E.q j) x)) × ℝ in 𝓝 0,
        E.q j (x + NormalCoordinates.linearEquiv (NormalCoordinates.unitNormal (gradient (E.q j) x))
          (NormalCoordinates.unitNormal_norm (E.regular j x (by simpa only [domain, E.frontier_eq j, mem_ofPred_eq] using hx))) p) = E.c j ↔
            ψ p.1 = p.2) := by
  have he : E.q j x = E.c j := by simpa only [domain, E.frontier_eq j, mem_ofPred_eq] using hx
  obtain ⟨ψ, hψ, hs, hl, _⟩ := NormalCoordinates.regular_level_graph (E.smooth j) x (E.regular j x he)
  exact ⟨ψ, hψ, hs, by simpa only [he] using hl⟩

end SmoothInnerExhaustion

end HotSpots.ConvexExhaustion
