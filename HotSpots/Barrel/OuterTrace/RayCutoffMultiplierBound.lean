import HotSpots.Barrel.OuterTrace.RayZeroEndpointCollar
import HotSpots.Barrel.RadialSpectrum.L2VectorMultiplier
import HotSpots.Barrel.RadialSpectrum.BarrelProfileRepresentatives

/-! Quantitative control of the extra gradient term produced by a radial
cutoff. The coefficient is allowed to be merely measurable. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
variable {β E : Type*} [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ν : Measure β) [SFinite ν] {p : ℕ} [NeZero p] (hp : 0 < p)
  {f g : ℝ × β → ℝ} {H : ℝ × β → E}

include hp in
theorem ray_zero_endpoint_multiplier_bound {delta K : ℝ}
    (hd0 : 0 < delta) (hd1 : delta < 1 / 4) (hK : 0 ≤ K)
    (hf : MemLp f 2 ((beta p).prod ν)) (hg : MemLp g 2 ((beta p).prod ν))
    (hH : AEStronglyMeasurable H ((beta p).prod ν))
    (hHb : ∀ᵐ z ∂(beta p).prod ν, ‖H z‖ ≤ K / delta)
    (hHz : ∀ᵐ z ∂(beta p).prod ν, z.1 ≤ 1 - 2 * delta → H z = 0)
    (hsec : ∀ᵐ y ∂ν, ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F (1 - 2 * delta) 1 ∧
      F =ᵐ[beta p] (fun s => f (s, y)) ∧
      deriv F =ᵐ[volume.restrict (Ioo (1 - 2 * delta) 1)] (fun s => g (s, y)) ∧
      F 1 = 0) :
    (∫ z, ‖f z • H z‖ ^ 2 ∂(beta p).prod ν) ≤
      4 * K ^ 2 * betaCollarFactor p *
        ∫ z, ‖g z‖ ^ 2 ∂((beta p).restrict (Ioo (1 - 2 * delta) 1)).prod ν := by
  classical
  let A : Set (ℝ × β) := Ioo (1 - 2 * delta) 1 ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hmul : MemLp (fun z => f z • H z) 2 ((beta p).prod ν) := by
    apply hf.of_le_mul (c := K / delta) (hf.1.smul hH)
    filter_upwards [hHb] with z hz
    change ‖f z • H z‖ ≤ K / delta * ‖f z‖
    rw [norm_smul, mul_comm (K / delta)]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hright := (hf.norm.integrable_sq.indicator hA).const_mul ((K / delta) ^ 2)
  have hib : ∀ᵐ z ∂(beta p).prod ν,
      ‖f z • H z‖ ^ 2 ≤ (K / delta) ^ 2 * A.indicator (fun z => ‖f z‖ ^ 2) z := by
    filter_upwards [hHb, hHz, Measure.quasiMeasurePreserving_fst.ae (beta_ae_unit hp)] with z hz hz0 hs
    by_cases hin : 1 - 2 * delta < z.1
    · rw [indicator_of_mem (show z ∈ A from ⟨⟨hin, hs.2⟩, mem_univ _⟩), norm_smul, mul_pow]
      have hh : ‖H z‖ ^ 2 ≤ (K / delta) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (mul_comm _ _)
    · rw [hz0 (not_lt.mp hin), smul_zero, norm_zero, zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hi := integral_mono_ae hmul.norm.integrable_sq hright hib
  rw [integral_const_mul, integral_indicator hA] at hi
  have hmeasure : ((beta p).prod ν).restrict A =
      ((beta p).restrict (Ioo (1 - 2 * delta) 1)).prod ν :=
    (Measure.restrict_prod_eq_prod_univ _).symm
  rw [hmeasure] at hi
  have hc := ray_zero_endpoint_collar ν hp (by linarith : (1 / 2 : ℝ) ≤ 1 - 2 * delta)
    (by linarith : 1 - 2 * delta < 1) hf hg hsec
  have hbound := hi.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg (K / delta)))
  have he : (K / delta) ^ 2 *
      (betaCollarFactor p * (1 - (1 - 2 * delta)) ^ 2 *
        ∫ z, ‖g z‖ ^ 2 ∂((beta p).restrict (Ioo (1 - 2 * delta) 1)).prod ν) =
      4 * K ^ 2 * betaCollarFactor p *
        ∫ z, ‖g z‖ ^ 2 ∂((beta p).restrict (Ioo (1 - 2 * delta) 1)).prod ν := by
    field_simp [hd0.ne']
    ring
  exact hbound.trans_eq he

end HotSpots.Barrel
