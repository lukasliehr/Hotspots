import HotSpots.Barrel.HeatLift.CompactH1Test
import HotSpots.Regularity.SmoothHeat.ClassicalDivergence

/-! Integration by parts for a weak vector field against a compactly
supported actual full graph pair, with every coordinate accounted for. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots
variable {d : ℕ} {D F : Set (Space d)} {V Q : Space d → Space d} {q : Space d → ℝ}
  {g : Fin d → Space d → ℝ}

theorem compact_weak_divergence
    (hD : IsBoundedConvexDomain D) (hF : IsCompact F) (hFD : F ⊆ D)
    (hq : HasH1Gradient D q Q)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → q x = 0)
    (hV : ∀ i : Fin d, HasWeakPartial D (EuclideanSpace.single i 1) (fun x => V x i) (g i)) :
    (∫ x in D, inner ℝ (V x) (Q x)) =
      -(∫ x in D, (∑ i : Fin d, g i x) * q x) := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  have hcomponent (i : Fin d) :
      (∫ x in D, q x * g i x) + (∫ x in D, inner ℝ (Q x) (V x i • e i)) = 0 :=
    (hV i).compact_h1_test hD hF hFD hq hz
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hcomponent i)
  rw [Finset.sum_add_distrib] at hsum
  have hiL (i : Fin d) : Integrable (fun x => q x * g i x) (volume.restrict D) :=
    hq.1.integrable_mul (hV i).2.1
  have hiR (i : Fin d) : Integrable (fun x => inner ℝ (Q x) (V x i • e i)) (volume.restrict D) := by
    have ht : MemLp (fun x => V x i • e i) 2 (volume.restrict D) :=
      L2VectorMultiplier.memLp (fun _ => e i) aestronglyMeasurable_const
        (Eventually.of_forall fun _ => le_rfl) (hV i).1
    exact L2Raw.integrable_inner hq.2.1 ht
  have hl : (∑ i : Fin d, ∫ x in D, q x * g i x) =
      ∫ x in D, (∑ i : Fin d, g i x) * q x := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hiL i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (∑ i : Fin d, q x * g i x) = (∑ i : Fin d, g i x) * q x
      rw [← Finset.mul_sum, mul_comm]
  have hv (x : Space d) : (∑ i : Fin d, V x i • e i) = V x := by
    simpa only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (V x)
  have hr : (∑ i : Fin d, ∫ x in D, inner ℝ (Q x) (V x i • e i)) =
      ∫ x in D, inner ℝ (V x) (Q x) := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hiR i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (∑ i : Fin d, inner ℝ (Q x) (V x i • e i)) = inner ℝ (V x) (Q x)
      rw [← inner_sum, hv, real_inner_comm]
  rw [hl,hr] at hsum
  linarith

end HotSpots
