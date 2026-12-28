import HotSpots.Core.Interval.WeightedGraphNormBound
import HotSpots.Core.Interval.IntervalMixedSpace

/-! Continuous representatives and pointwise bounds on the actual weighted
interval graph, with an explicit density lower bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Interval

open RealLine WeightedSobolev

def weightedRepresentative {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (u : graph W) : ℝ → ℝ :=
  representative hA (toBaseGraph W u)

theorem weightedRepresentative_continuous {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (u : graph W) :
    ContinuousOn (weightedRepresentative hA W u) (Icc 0 A) :=
  representative_continuous hA _

theorem weightedRepresentative_ae {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (u : graph W) :
    weightedRepresentative hA W u =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap W u ∘ point) :=
  (representative_ae hA _).trans
    ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq (toBaseGraph_scalar_ae W u))

theorem weightedRepresentative_eq {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (u : graph W)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 A))
    (heq : F =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap W u ∘ point)) :
    EqOn (weightedRepresentative hA W u) F (Icc 0 A) :=
  continuous_representative_unique hA (weightedRepresentative_continuous hA W u) hF
    ((weightedRepresentative_ae hA W u).trans heq.symm)

theorem weightedRepresentative_add {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (u v : graph W)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    weightedRepresentative hA W (u + v) x = weightedRepresentative hA W u x + weightedRepresentative hA W v x := by
  unfold weightedRepresentative
  rw [map_add, representative_add hA _ _ hx]

theorem weightedRepresentative_smul {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (r : ℝ) (u : graph W)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    weightedRepresentative hA W (r • u) x = r * weightedRepresentative hA W u x := by
  unfold weightedRepresentative
  rw [map_smul, representative_smul hA r _ hx]

theorem weightedRepresentative_norm_le {A c : ℝ} (hA : 0 < A) (W : Weight (domain A)) (hc : 0 < c)
    (hd : ∀ᵐ y ∂volume.restrict (domain A), c ≤ (W.density y : ℝ)) (u : graph W)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖weightedRepresentative hA W u x‖ ≤
      (((Real.sqrt A)⁻¹ + Real.sqrt A) * (Real.sqrt c)⁻¹) * ‖u‖ := by
  apply (representative_norm_le hA (toBaseGraph W u) hx).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_toBaseGraph_le_of_bound W hc hd u) (by positivity)

end HotSpots.Interval
