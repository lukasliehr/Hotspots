import HotSpots.Heat.Gradient.BernsteinLocalExtensions
import HotSpots.Heat.Semigroup.NeumannHeatOrder
import HotSpots.Sobolev.Approximation.BoundedGradientRepresentative

/-! The finite positive-strip realization premise for the actual heat operator.
The value bound is derived from its proved essential contraction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.ClassicalPDE
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

structure NeumannRealizationOn (W : Weight D) (hd : 0 < d) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (q : Space d → ℝ) (c : ℝ) (U : Space d → ℝ) (f : ScalarL2 W)
    (F : ℝ × Space d → ℝ) (J : Set ℝ) : Prop where
  regular : ∀ t ∈ J, ∀ x, q x ≤ c → ContDiffAt ℝ 4 F (t, x)
  heat : ∀ t ∈ J, ∀ x, q x < c →
    directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
      inner ℝ (gradient U x) (gradient (spatialSlice F t) x)
  neumann : ∀ t ∈ J, ∀ x, q x = c →
    inner ℝ (gradient (spatialSlice F t) x) (NormalCoordinates.unitNormal (gradient q x)) = 0
  represents : ∀ t : ℝ≥0, (t : ℝ) ∈ J →
    neumannHeat W hd ho hb hc hn t f =ᵐ[W.measure] spatialSlice F t

def FiniteHeatRealization (W : Weight D) (hd : 0 < d) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (q : Space d → ℝ) (c : ℝ) (U : Space d → ℝ) (f : ScalarL2 W) : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → ∃ (J : Set ℝ) (F : ℝ × Space d → ℝ),
    IsOpen J ∧ J ⊆ Ioi 0 ∧ Icc s t ⊆ J ∧ NeumannRealizationOn W hd ho hb hc hn q c U f F J

namespace NeumannRealizationOn
variable {W : Weight D} {hd : 0 < d} {ho : IsOpen D}
  {hb : Bornology.IsBounded D} {hc : Convex ℝ D} {hn : D.Nonempty}
  {q U : Space d → ℝ} {c : ℝ} {f : ScalarL2 W} {F : ℝ × Space d → ℝ} {J : Set ℝ}

theorem continuous_slice (h : NeumannRealizationOn W hd ho hb hc hn q c U f F J)
    (hcl : closure D = {x | q x ≤ c}) {t : ℝ} (ht : t ∈ J) :
    ContinuousOn (spatialSlice F t) (closure D) := by
  intro x hx
  exact (spatialSlice_contDiffAt (h.regular t ht x (by rwa [hcl] at hx))).continuousAt.continuousWithinAt

theorem with_bound (h : NeumannRealizationOn W hd ho hb hc hn q c U f F J)
    (hcl : closure D = {x | q x ≤ c}) (hJ : J ⊆ Ioi 0) {M : ℝ}
    (hf : ∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) : SmoothNeumannOn q c U F M J := by
  refine ⟨h.regular, h.heat, h.neumann, ?_⟩
  intro t ht x hx
  let τ : ℝ≥0 := ⟨t, (hJ ht).le⟩
  have hre := h.represents τ ht
  have hbound := neumannHeat_ae_norm_le W hd ho hb hc hn τ f M hf
  have hbnd : ∀ᵐ y ∂volume.restrict D, ‖spatialSlice F t y‖ ≤ M := by
    apply W.ae_iff.mp
    filter_upwards [hre, hbound] with y hy hb
    rwa [hy] at hb
  have hall := DomainBasics.closure_norm_le_of_ae ho (h.continuous_slice hcl ht) hbnd
  exact hall x (by rwa [hcl])

end NeumannRealizationOn
end HotSpots.ClassicalPDE
