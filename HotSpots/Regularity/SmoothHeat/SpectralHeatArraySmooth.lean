import HotSpots.Regularity.SmoothHeat.SpectralHeatArrayLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Positive-time smoothness in each actual finite weak-array space, and
identification of the scalar limit with the original spectral heat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open Spectral
variable {d r : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}

theorem SpectralArrayData.heatLimit_contDiffOn_nat (E : SpectralArrayData W s r)
    (f : ScalarL2 W) (m k : ℕ) :
    ContDiffOn ℝ m (fun t => E.heatLimit k t f) (Ioi 0) := by
  induction m generalizing k with
  | zero =>
    apply contDiffOn_zero.mpr
    intro t ht
    exact (E.heatLimit_deriv k ht f).continuousAt.continuousWithinAt
  | succ m ih =>
    have h : ContDiffOn ℝ ((m : ℕ∞ω) + 1) (fun t => E.heatLimit k t f) (Ioi 0) := by
      apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
      refine ⟨fun t ht => (E.heatLimit_deriv k ht f).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (ih (k + 1)).congr (fun t ht => (E.heatLimit_deriv k ht f).deriv)
    simpa using h

theorem SpectralArrayData.heatLimit_contDiffOn (E : SpectralArrayData W s r)
    (f : ScalarL2 W) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun t => E.heatLimit k t f) (Ioi 0) :=
  contDiffOn_infty.mpr (fun m => E.heatLimit_contDiffOn_nat f m k)

theorem SpectralArrayData.heatLimit_scalar (E : SpectralArrayData W s r)
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    WeakArray.scalarMap D (2 * r) (E.heatLimit 0 t f) =
      W.toBase ℝ (Spectral.heat s.basis (Variational.formValue (scalarMap W) s)
        (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f) := by
  let μ := Variational.formValue (scalarMap W) s
  have hlim := (heat_hasSum s.basis μ (Variational.formValue_nonneg _ s (scalarMap_norm_le_one W)) t f).tendsto_sum_nat
  have hbase := ((W.toBase ℝ).continuous.tendsto _).comp hlim
  have harray := ((WeakArray.scalarMap D (2 * r)).continuous.tendsto _).comp (E.heatJet_tendsto 0 ht f)
  have he (N : ℕ) : WeakArray.scalarMap D (2 * r) (E.heatJet (Finset.range N) 0 t f) =
      W.toBase ℝ (∑ i ∈ Finset.range N, (heatFactor (μ i) t * inner ℝ f (s.basis i)) • s.basis i) := by
    rw [heatJet, E.finite_scalar, finitePower_scalar]
    have hcoeff (i : ℕ) : heatJetFactor 0 (Variational.formValue (scalarMap W) s i) t = heatFactor (μ i) t := by
      unfold heatJetFactor heatFactor
      dsimp only [μ]
      simp only [pow_zero, one_mul]
      congr 1
      ring
    simp only [pow_zero, mul_one, hcoeff]
  have harray' := harray.congr (fun N => he N)
  exact tendsto_nhds_unique harray' hbase

end HotSpots.WeightedSobolev
