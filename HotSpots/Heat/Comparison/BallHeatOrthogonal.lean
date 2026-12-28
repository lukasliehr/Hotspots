import HotSpots.Heat.Comparison.BallHeatVariance
import HotSpots.Sobolev.Cylinder.WeightedOrthogonal
import HotSpots.Heat.Comparison.FormHeatIsometry

/-! Orthogonal invariance of the actual ordinary ball heat, first through
the full weak form and then at every point of the closed ball. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

theorem orthogonal_surjective (W : Weight D) (ho : IsOpen D)
    (S : Space d ≃ₗᵢ[ℝ] Space d) (he : S ⁻¹' D = D) (hei : S.symm ⁻¹' D = D)
    (hp : MeasurePreserving S W.measure W.measure)
    (hpi : MeasurePreserving S.symm W.measure W.measure) :
    Function.Surjective (orthogonal S W W he hp) := by
  intro u
  refine ⟨orthogonal S.symm W W hei hpi u, ?_⟩
  apply scalarMap_injective W ho
  apply Lp.ext
  have hi := hp.quasiMeasurePreserving.ae_eq (orthogonal_scalar S.symm W W hei hpi u)
  filter_upwards [orthogonal_scalar S W W he hp (orthogonal S.symm W W hei hpi u), hi]
    with x hx hy
  dsimp only [Function.comp_def] at hy
  rw [hx, hy, S.symm_apply_apply]

theorem neumannHeat_orthogonal (W : Weight D) (hd : 0 < d)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (S : Space d ≃ₗᵢ[ℝ] Space d) (he : S ⁻¹' D = D) (hei : S.symm ⁻¹' D = D)
    (hp : MeasurePreserving S W.measure W.measure)
    (hpi : MeasurePreserving S.symm W.measure W.measure) (t : ℝ≥0) (f : ScalarL2 W) :
    neumannHeat W hd ho hb hc hn t (Lp.compMeasurePreservingₗᵢ ℝ S hp f) =
      Lp.compMeasurePreservingₗᵢ ℝ S hp (neumannHeat W hd ho hb hc hn t f) := by
  apply Variational.heatOperator_isometry (scalarMap W) (scalarMap_norm_le_one W)
    (orthogonal S W W he hp) (Lp.compMeasurePreservingₗᵢ ℝ S hp)
    (orthogonal_surjective W ho S he hei hp hpi)
  intro u
  apply Lp.ext
  exact (orthogonal_scalar S W W he hp u).trans (Lp.coeFn_compMeasurePreserving _ hp).symm

end HotSpots.WeightedSobolev

namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}

theorem orthogonal_preimage (S : Space n ≃ₗᵢ[ℝ] Space n) :
    S ⁻¹' ball 0 R = ball 0 R := by
  ext x
  simp [mem_ball, dist_zero_right]

theorem orthogonal_preserving (S : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving S (OrdinaryNeumann.weight (ball (0 : Space n) R)).measure
      (OrdinaryNeumann.weight (ball (0 : Space n) R)).measure := by
  simpa only [OrdinaryNeumann.weight, BoundedWeight.one_measure, orthogonal_preimage]
    using Orthogonal.preserving S (ball 0 R)

def closedAction (S : Space n ≃ₗᵢ[ℝ] Space n)
    (x : closure (ball (0 : Space n) R)) : closure (ball (0 : Space n) R) :=
  ⟨S x.1, by
    change x.1 ∈ S.toHomeomorph ⁻¹' closure (ball 0 R)
    rw [S.toHomeomorph.preimage_closure]
    change x.1 ∈ closure (S ⁻¹' ball 0 R)
    rw [orthogonal_preimage]
    exact x.2⟩

def pullback (S : Space n ≃ₗᵢ[ℝ] Space n)
    (f : C(closure (ball (0 : Space n) R), ℝ)) : C(closure (ball (0 : Space n) R), ℝ) :=
  f.comp ⟨closedAction S, (S.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]

theorem pullback_input (S : Space n ≃ₗᵢ[ℝ] Space n)
    (f : C(closure (ball (0 : Space n) R), ℝ)) :
    closureInput (OrdinaryNeumann.weight (ball (0 : Space n) R)) isOpen_ball isBounded_ball (pullback S f) =
      Lp.compMeasurePreservingₗᵢ ℝ S (orthogonal_preserving S)
        (closureInput (OrdinaryNeumann.weight (ball (0 : Space n) R)) isOpen_ball isBounded_ball f) := by
  let W := OrdinaryNeumann.weight (ball (0 : Space n) R)
  apply Lp.ext
  have htrans := (orthogonal_preserving (R := R) S).quasiMeasurePreserving.ae_eq
    (closureInput_ae W isOpen_ball isBounded_ball f)
  filter_upwards [closureInput_ae W isOpen_ball isBounded_ball (pullback S f), htrans,
    Lp.coeFn_compMeasurePreserving (closureInput W isOpen_ball isBounded_ball f)
      (orthogonal_preserving S), W.ae_iff.mpr (ae_restrict_mem measurableSet_ball)] with x hx ht hp hxD
  change (closureInput W isOpen_ball isBounded_ball (pullback S f)) x =
    (Lp.compMeasurePreserving S (orthogonal_preserving S)
      (closureInput W isOpen_ball isBounded_ball f)) x
  dsimp only [Function.comp_def] at ht hp
  have hxS : S x ∈ closure (ball (0 : Space n) R) :=
    (closedAction S ⟨x, subset_closure hxD⟩).2
  rw [hx, hp, ht, closureExtend_apply _ (subset_closure hxD), closureExtend_apply f hxS]
  rfl

theorem heat_pullback (hn : 0 < n) (hR : 0 < R) (S : Space n ≃ₗᵢ[ℝ] Space n)
    (t : ℝ≥0) (f : C(closure (ball (0 : Space n) R), ℝ)) :
    heat hn hR t (pullback S f) = pullback S (heat hn hR t f) := by
  let W := OrdinaryNeumann.weight (ball (0 : Space n) R)
  apply closureInput_injective W isOpen_ball isBounded_ball
  change closureInput W isOpen_ball isBounded_ball
    (continuousNeumannHeat W hn isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR))
      (OrdinaryNeumann.zero_density _) t (pullback S f)) = _
  rw [continuousNeumannHeat_input, pullback_input, pullback_input]
  rw [neumannHeat_orthogonal W hn isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    S (orthogonal_preimage S) (orthogonal_preimage S.symm)
    (orthogonal_preserving S) (orthogonal_preserving S.symm)]
  congr 1
  exact (continuousNeumannHeat_input W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _) t f).symm

theorem heat_invariant (hn : 0 < n) (hR : 0 < R) (S : Space n ≃ₗᵢ[ℝ] Space n)
    (t : ℝ≥0) (f : C(closure (ball (0 : Space n) R), ℝ)) (hf : pullback S f = f) :
    pullback S (heat hn hR t f) = heat hn hR t f := by
  rw [← heat_pullback, hf]

end HotSpots.OrdinaryBallHeat
