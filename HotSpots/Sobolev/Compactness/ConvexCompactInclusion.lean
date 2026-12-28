import HotSpots.Sobolev.Compactness.GridAveraging
import HotSpots.Spectrum.Forms.WeightedResolvent
import HotSpots.Spectrum.Forms.NeumannResolvent
import HotSpots.Sobolev.Compactness.OperatorApproximation

/-! Compactness of the actual Neumann scalar inclusion, by finite mesh approximation. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.Grid

variable {d : ℕ} {K : Set (Space d)} [IsFiniteMeasure (volume.restrict K)]

def meshConstant (d : ℕ) : ℝ := Real.sqrt (((2 : ℝ) ^ d / 2) * d)

theorem meshConstant_nonneg (d : ℕ) : 0 ≤ meshConstant d := Real.sqrt_nonneg _

theorem averaging_inclusion_error (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ‖(averaging ho hb hℓ).comp (Sobolev.scalarMap K) - Sobolev.scalarMap K‖ ≤ meshConstant d * ℓ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (meshConstant_nonneg d) hℓ.le)
  intro u
  rw [sub_apply, ContinuousLinearMap.comp_apply, norm_sub_rev]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (meshConstant_nonneg d) hℓ.le) (norm_nonneg _))).mp
  rw [mul_pow, mul_pow, meshConstant, Real.sq_sqrt (by positivity)]
  exact (averaging_error_bound ho hb hc hℓ u).trans
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (Sobolev.norm_gradientMap_le u)) (by positivity))

end Grid

namespace Sobolev

variable {d : ℕ} {K : Set (Space d)}

theorem scalarMap_isCompactOperator (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) :
    IsCompactOperator (scalarMap K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let ℓ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hp (n : ℕ) : 0 < ℓ n := pow_pos (by norm_num) _
  let P : ℕ → graph K →L[ℝ] ScalarL2 K := fun n => (Grid.averaging ho hb (hp n)).comp (scalarMap K)
  have hnorm : Tendsto (fun n => ‖P n - scalarMap K‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (P n - scalarMap K).opNorm_nonneg) (fun n => Grid.averaging_inclusion_error ho hb hc (hp n))
    have hl : Tendsto ℓ atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hl.const_mul (Grid.meshConstant d)
  apply compact_of_norm_approximation (scalarMap K) P hnorm
  exact Eventually.of_forall fun n => (Grid.averaging_isCompactOperator ho hb (hp n)).comp_clm (scalarMap K)

theorem resolvent_isCompactOperator (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) :
    IsCompactOperator (resolvent K) :=
  resolvent_compact_of_inclusion (scalarMap_isCompactOperator ho hb hc)

end Sobolev

namespace WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem scalarMap_isCompactOperator (w : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) :
    IsCompactOperator (scalarMap w) := by
  have he : scalarMap w = (w.fromBase ℝ).comp ((Sobolev.scalarMap K).comp (toBaseGraph w)) := by
    apply ContinuousLinearMap.ext
    intro u
    change scalarMap w u = w.fromBase ℝ (w.toBase ℝ (scalarMap w u))
    exact (w.fromBase_toBase ℝ (scalarMap w u)).symm
  rw [he]
  exact ((Sobolev.scalarMap_isCompactOperator ho hb hc).comp_clm (toBaseGraph w)).clm_comp (w.fromBase ℝ)

theorem resolvent_isCompactOperator (w : Weight K)
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) :
    IsCompactOperator (resolvent w) :=
  resolvent_compact_of_inclusion w (scalarMap_isCompactOperator w ho hb hc)

end WeightedSobolev
end HotSpots
