import HotSpots.Wings.Confinement.GaussianSlabGreen
import HotSpots.Wings.Confinement.SlabBarrierComparison

/-! The affine Gaussian barrier has nonnegative weak residual, with the
terminal trace contribution retained. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Wing

open Cylinder WeightedSobolev

theorem affineSlabGraph_energy {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : Weight (slab a b B))
    (s k : ℝ) (v : graph W) :
    energy W (affineSlabGraph ho hb W s k) v = k * ∫ z, axial n (gradientMap W v z) ∂W.measure := by
  rw [energy_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [affineSlabGraph_gradient ho hb W s k] with z hz
  rw [hz, real_inner_smul_left, real_inner_comm, inner_axis]

theorem affineSlabGraph_inner {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (W : Weight (slab a b B))
    (s k : ℝ) (v : graph W) :
    inner ℝ (scalarMap W (affineSlabGraph ho hb W s k)) (scalarMap W v) =
      ∫ z, affineAxial n s k z * scalarMap W v z ∂W.measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [affineSlabGraph_scalar ho hb W s k] with z hz
  rw [hz]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem gaussian_affine_residual {n : ℕ} {a b ell s k lam : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) {r : Space n → ℝ} (hrc : ContinuousOn r (closure B))
    (hr : ∀ y ∈ closure B, 0 < r y) (W : Weight (slab a b B))
    (hW : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab a b B)] slabGaussianDensity ell s r)
    (hk : 0 ≤ k)
    (hcoeff : ∀ z ∈ slab a b B, lam * affineAxial n s k z ≤ k * gaussianDrift ell s r z)
    (v : graph W) (hv : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z)
    (hv0 : weightedSlabTrace hab ho hb hc hn false W v = 0) :
    0 ≤ energy W (affineSlabGraph ho hb W s k) v -
      lam * inner ℝ (scalarMap W (affineSlabGraph ho hb W s k)) (scalarMap W v) := by
  have hgreen := gaussianSlab_green hab ho hb hc hn hrc hr W hW v
  have hz : (∫ y in B, weightedSlabTrace hab ho hb hc hn false W v y * gaussianFiber ell s (r y) a) = 0 := by
    rw [hv0]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict B)] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  rw [hz, sub_zero] at hgreen
  have hboundary : 0 ≤ ∫ y in B,
      weightedSlabTrace hab ho hb hc hn true W v y * gaussianFiber ell s (r y) b := by
    apply integral_nonneg_of_ae
    filter_upwards [weightedSlabTrace_nonneg hab ho hb hc hn true W v hv] with y hy
    exact mul_nonneg hy (Real.exp_pos _).le
  have hq2 : MemLp (affineAxial n s k) 2 W.measure :=
    W.memLp_iff.mpr (memLp_of_continuousOn_closure (slab_open ho) (slab_bounded hb)
      (affineAxial_continuous n s k).continuousOn)
  have hd2 : MemLp (gaussianDrift ell s r) 2 W.measure :=
    W.memLp_iff.mpr (memLp_of_continuousOn_closure (slab_open ho) (slab_bounded hb)
      (gaussian_coefficients_continuousOn ell s hrc hr).2)
  have hInt : lam * (∫ z, affineAxial n s k z * scalarMap W v z ∂W.measure) ≤
      k * (∫ z, gaussianDrift ell s r z * scalarMap W v z ∂W.measure) := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae ((hq2.integrable_mul (Lp.memLp (scalarMap W v))).const_mul lam)
      ((hd2.integrable_mul (Lp.memLp (scalarMap W v))).const_mul k)
    filter_upwards [hv, W.ae_iff.mpr (ae_restrict_mem (slab_open ho).measurableSet)] with z hz hzD
    simpa only [mul_assoc, Pi.mul_apply] using mul_le_mul_of_nonneg_right (hcoeff z hzD) hz
  rw [affineSlabGraph_energy, affineSlabGraph_inner, hgreen]
  nlinarith [mul_nonneg hk hboundary]

theorem gaussian_affine_barrier {n : ℕ} {a b ell s k lam H : ℝ} {B : Set (Space n)}
    (hab : a < b) (hs : s ≤ a) (hell : 0 < ell) (hlam : lam < ell)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    {r : Space n → ℝ} (hrc : ContinuousOn r (closure B))
    (hr : ∀ y ∈ closure B, 0 < r y ∧ r y ≤ 1) (W : Weight (slab a b B))
    (hW : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab a b B)] slabGaussianDensity ell s r)
    (hk : 0 ≤ k) (hH : 0 ≤ H)
    (hcoeff : ∀ z ∈ slab a b B, lam * affineAxial n s k z ≤ k * gaussianDrift ell s r z)
    (F : graph W)
    (hFtrace : ∀ᵐ y ∂volume.restrict B, |weightedSlabTrace hab ho hb hc hn false W F y| ≤ H)
    (hFweak : ∀ v : graph W, weightedSlabTrace hab ho hb hc hn false W v = 0 →
      energy W F v = lam * inner ℝ (scalarMap W F) (scalarMap W v)) :
    ∀ᵐ z ∂volume.restrict (slab a b B), |scalarMap W F z| ≤ H * affineAxial n s k z := by
  have hqtrace : ∀ᵐ y ∂volume.restrict B, 1 ≤ weightedSlabTrace hab ho hb hc hn false W
      (affineSlabGraph ho hb W s k) y := by
    filter_upwards [affineSlabGraph_trace hab ho hb hc hn W s k false] with y hy
    rw [hy]
    change 1 ≤ 1 + k * (a - s)
    exact le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr hs))
  have h := slab_barrier_abs hab ho hb hc hn W hlam hH
    (gaussian_slab_gap hab hs hell ho hb hc hn r (fun y hy => hr y (subset_closure hy)) W hW)
    (affineSlabGraph ho hb W s k) hqtrace
    (gaussian_affine_residual hab ho hb hc hn hrc (fun y hy => (hr y hy).1) W hW hk hcoeff)
    F hFtrace hFweak
  filter_upwards [h, W.ae_iff.mp (affineSlabGraph_scalar ho hb W s k)] with z hz he
  rwa [he] at hz

end HotSpots.Wing
