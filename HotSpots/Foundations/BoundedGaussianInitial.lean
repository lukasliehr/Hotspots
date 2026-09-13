import HotSpots.Foundations.BoundedGaussianData

/-! The bounded-data initial condition in the actual domain Hilbert space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.EuclideanHeat
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
  {q : Space d → ℝ} [IsFiniteMeasure (dataMeasure D q)]

theorem dataMeasure_L2_initial (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x)
    (h1 : ∀ᵐ x ∂volume.restrict D, q x ≤ 1)
    (f : ScalarL2 (OrdinaryNeumann.weight D))
    (hf : f =ᵐ[(OrdinaryNeumann.weight D).measure] q) :
    Tendsto (measureL2 (dataMeasure D q) hb.isCompact_closure (dataMeasure_support ho q) ho hb)
      (𝓝[>] 0) (𝓝 f) := by
  let μ := dataMeasure D q
  let F := measureL2 μ hb.isCompact_closure (dataMeasure_support ho q) ho hb
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖F t - f‖ ^ 2 = ∫ x in D, ‖measureIntegral μ t x - q x‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [BoundedWeight.l2_norm_sq_integral]
    have hh : (∫ x, ‖(F t - f) x‖ ^ 2 ∂(OrdinaryNeumann.weight D).measure) =
        ∫ x, ‖measureIntegral μ t x - q x‖ ^ 2 ∂(OrdinaryNeumann.weight D).measure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (F t) f,
        measureL2_ae μ hb.isCompact_closure (dataMeasure_support ho q) ho hb ht, hf] with x hs hx hfx
      rw [hs, Pi.sub_apply, hx, hfx]
    rw [hh, BoundedWeight.one_measure]
  have hn : Tendsto (fun t => ‖F t - f‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (dataMeasure_gaussian_initial ho hb hq h0 h1).congr' (Filter.EventuallyEq.symm he)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn.sqrt

end HotSpots.EuclideanHeat
