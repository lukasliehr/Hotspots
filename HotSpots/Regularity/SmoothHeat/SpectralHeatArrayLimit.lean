import HotSpots.Regularity.SmoothHeat.SpectralFiniteHeat
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Actual finite spectral heat sums converge uniformly on each positive
strip in every finite weak-array norm, together with every time derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral
variable {d r : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}

theorem SpectralArrayData.heatJet_uniformCauchy (E : SpectralArrayData W s r) (k : ℕ)
    {a : ℝ} (ha : 0 < a) (f : ScalarL2 W) :
    UniformCauchySeqOn (fun N t => E.heatJet (Finset.range N) k t f) atTop (Ici a) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun N => E.heatBound k a * ‖coefficientTail s.basis N f‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (coefficientTail_norm_tendsto s.basis f).const_mul (E.heatBound k a)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n hn t hat => ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm, E.heatJet_sub m n k hmn]
    exact (E.heatJet_tail_le m n k ha hat f).trans_lt (hN m hm)
  · rw [dist_eq_norm, E.heatJet_sub n m k hnm]
    exact (E.heatJet_tail_le n m k ha hat f).trans_lt (hN n hn)

def SpectralArrayData.heatLimit (E : SpectralArrayData W s r) (k : ℕ) (t : ℝ)
    (f : ScalarL2 W) : WeakArray.graph D (2 * r) :=
  limUnder atTop (fun N => E.heatJet (Finset.range N) k t f)

theorem SpectralArrayData.heatJet_tendsto (E : SpectralArrayData W s r) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    Tendsto (fun N => E.heatJet (Finset.range N) k t f) atTop (𝓝 (E.heatLimit k t f)) :=
  ((E.heatJet_uniformCauchy k ht f).cauchySeq (show t ∈ Ici t from by simp)).tendsto_limUnder

theorem SpectralArrayData.heatJet_uniform (E : SpectralArrayData W s r) (k : ℕ)
    {a : ℝ} (ha : 0 < a) (f : ScalarL2 W) :
    TendstoUniformlyOn (fun N t => E.heatJet (Finset.range N) k t f)
      (fun t => E.heatLimit k t f) atTop (Ici a) :=
  (E.heatJet_uniformCauchy k ha f).tendstoUniformlyOn_of_tendsto
    (fun t ht => E.heatJet_tendsto k (ha.trans_le ht) f)

theorem SpectralArrayData.heatLimit_norm_le (E : SpectralArrayData W s r) (k : ℕ)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (f : ScalarL2 W) :
    ‖E.heatLimit k t f‖ ≤ E.heatBound k a * ‖f‖ :=
  le_of_tendsto (E.heatJet_tendsto k (ha.trans_le hat) f).norm
    (Eventually.of_forall fun N => E.heatJet_norm_le (Finset.range N) k ha hat f)

theorem SpectralArrayData.heatLimit_deriv (E : SpectralArrayData W s r) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    HasDerivAt (fun t => E.heatLimit k t f) (E.heatLimit (k + 1) t f) t := by
  have hhalf : 0 < t / 2 := half_pos ht
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi
    ((E.heatJet_uniform (k + 1) hhalf f).mono (Ioi_subset_Ici_self))
    (Eventually.of_forall fun N x _ => E.heatJet_deriv (Finset.range N) k x f)
    (fun x hx => E.heatJet_tendsto k (hhalf.trans hx) f)
  exact half_lt_self ht

end HotSpots.WeightedSobolev
