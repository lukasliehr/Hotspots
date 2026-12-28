import HotSpots.Regularity.SmoothHeat.SpectralHeatArraySmooth
import HotSpots.Regularity.SmoothHeat.FiniteCkJetOperator
import HotSpots.Regularity.SmoothHeat.SpaceTimeSeparatedDerivative

/-! The actual bounded extension converts array convergence to uniform
convergence of every prescribed finite spatial jet on a positive cylinder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral ClassicalPDE
variable {d r K : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}
  (A : SpectralArrayData W s r) (E : WeakArray.CkExtensionData D D K (2 * r))

def finiteSpaceTimeJet (N k : ℕ) (w : List (Fin d)) (hw : w.length ≤ K)
    (f : ScalarL2 W) (p : ℝ × Space d) : ℝ :=
  E.jetEval w hw p.2 (A.heatJet (Finset.range N) k p.1 f)

def spaceTimeJet (k : ℕ) (w : List (Fin d)) (hw : w.length ≤ K)
    (f : ScalarL2 W) (p : ℝ × Space d) : ℝ :=
  E.jetEval w hw p.2 (A.heatLimit k p.1 f)

theorem finiteSpaceTimeJet_eq (N k : ℕ) (w : List (Fin d)) (hw : w.length ≤ K)
    (f : ScalarL2 W) (p : ℝ × Space d) :
    finiteSpaceTimeJet A E N k w hw f p =
      ∑ i ∈ Finset.range N, (heatJetFactor k (Variational.formValue (scalarMap W) s i) p.1 *
        inner ℝ f (s.basis i)) * E.jetEval w hw p.2 (A.eigen i) := by
  unfold finiteSpaceTimeJet SpectralArrayData.heatJet SpectralArrayData.finite
  simp only [map_sum, map_smul, smul_eq_mul]

theorem finiteSpaceTimeJet_contDiff (N k j : ℕ) (w : List (Fin d)) (hw : w.length + j ≤ K)
    (f : ScalarL2 W) : ContDiff ℝ j (finiteSpaceTimeJet A E N k w (by omega) f) := by
  have he : finiteSpaceTimeJet A E N k w (by omega) f =
      fun p => ∑ i ∈ Finset.range N, (heatJetFactor k (Variational.formValue (scalarMap W) s i) p.1 *
        inner ℝ f (s.basis i)) * E.jetEval w (by omega) p.2 (A.eigen i) :=
    funext (finiteSpaceTimeJet_eq A E N k w (by omega) f)
  rw [he]
  apply ContDiff.sum
  intro i hi
  have hc : ContDiff ℝ j (heatJetFactor k (Variational.formValue (scalarMap W) s i)) :=
    (heatJetFactor_smooth k _).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  exact ((hc.comp contDiff_fst).mul contDiff_const).mul
    ((E.jetEval_contDiff w hw (A.eigen i)).comp contDiff_snd)

theorem spaceTimeJet_uniform (k : ℕ) (w : List (Fin d)) (hw : w.length ≤ K)
    {a : ℝ} (ha : 0 < a) (f : ScalarL2 W) :
    TendstoUniformlyOn (fun N => finiteSpaceTimeJet A E N k w hw f)
      (spaceTimeJet A E k w hw f) atTop {p | a ≤ p.1} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hC := E.bound_nonneg
  have hp : 0 < E.bound + 1 := by linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (A.heatJet_uniform k ha f)
    (ε / (E.bound + 1)) (div_pos hε hp)] with N hN p hpA
  have hd := hN p.1 hpA
  have he := E.jetEval_sub_bound w hw p.2 (A.heatLimit k p.1 f) (A.heatJet (Finset.range N) k p.1 f)
  rw [dist_eq_norm] at hd ⊢
  have hs : (E.bound + 1) * ‖A.heatLimit k p.1 f - A.heatJet (Finset.range N) k p.1 f‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hp).mp hd
  change ‖E.jetEval w hw p.2 (A.heatLimit k p.1 f) -
    E.jetEval w hw p.2 (A.heatJet (Finset.range N) k p.1 f)‖ < ε
  nlinarith [norm_nonneg (A.heatLimit k p.1 f - A.heatJet (Finset.range N) k p.1 f)]

end HotSpots.WeightedSobolev
