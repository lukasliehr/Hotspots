import HotSpots.Wings.Confinement.WingDensity
import HotSpots.Wings.Confinement.WeightedRayleighContinuity
import HotSpots.Core.Interval.NormalizedDensityBound

/-! Exact scalar and energy moments under a positive constant change of core density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {E : Space (n + 1) → ℝ} (W : Weight (CorePotential.core n)) {a : ℝ}
  (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (W.density z : ℝ)))

include hscale in
theorem core_scaled_integral (f : Space (n + 1) → ℝ) :
    (∫ z in CorePotential.core n, coreDensity E z * f z) = a * ∫ z, f z ∂W.measure := by
  rw [W.integral_density, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hscale] with z hz
  simp only [hz, smul_eq_mul, mul_assoc]

include hscale in
theorem core_scaled_square {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (CorePotential.core n) f G) :
    (∫ z in CorePotential.core n, coreDensity E z * f z ^ 2) =
      a * ‖scalarMap W (ofHasH1Gradient W hf)‖ ^ 2 :=
  (core_scaled_integral W hscale (fun z => f z ^ 2)).trans
    (congrArg (fun r : ℝ => a * r) (scalar_pair_norm_sq W hf).symm)

include hscale in
theorem core_scaled_energy {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (CorePotential.core n) f G) :
    (∫ z in CorePotential.core n, coreDensity E z * ‖G z‖ ^ 2) =
      a * energy W (ofHasH1Gradient W hf) (ofHasH1Gradient W hf) :=
  (core_scaled_integral W hscale (fun z => ‖G z‖ ^ 2)).trans
    (congrArg (fun r : ℝ => a * r) (pair_energy W hf).symm)

include hscale in
theorem core_scaled_rayleigh (ha : 0 < a) {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (CorePotential.core n) f G) :
    (∫ z in CorePotential.core n, coreDensity E z * ‖G z‖ ^ 2) /
      (∫ z in CorePotential.core n, coreDensity E z * f z ^ 2) =
      energy W (ofHasH1Gradient W hf) (ofHasH1Gradient W hf) / ‖scalarMap W (ofHasH1Gradient W hf)‖ ^ 2 := by
  rw [core_scaled_energy W hscale hf, core_scaled_square W hscale hf]
  exact mul_div_mul_left _ _ ha.ne'

end HotSpots.Wing

namespace HotSpots.CoreParity

theorem shifted_core_density_scale {n : ℕ} (hn : 0 < n) {D b : ℝ} (hD : 0 < D)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)
    {E : Space (n + 1) → ℝ} {s : ℝ}
    (hE : ∀ z ∈ closure (CorePotential.core n),
      E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s) :
    ∃ a : ℝ, 0 < a ∧ Wing.coreDensity E =ᵐ[volume.restrict (CorePotential.core n)]
      (fun z => a * ((probability hD hψ hb β hn).density z : ℝ)) := by
  let V := fullWeight hD hψ hb β n
  have hmass : 0 < V.measure.real univ := V.mass_real_pos (full_volume_ne_zero hn)
  refine ⟨Real.exp (-s) * V.measure.real univ, mul_pos (Real.exp_pos _) hmass, ?_⟩
  filter_upwards [ae_restrict_mem (Cylinder.slab_open Metric.isOpen_ball).measurableSet] with z hz
  change Real.exp (-E z) = (Real.exp (-s) * V.measure.real univ) * ((V.normalize (full_volume_ne_zero hn)).density z : ℝ)
  rw [hE z (subset_closure hz), neg_add, Real.exp_add, BoundedWeight.normalize_density]
  have hd : (V.density z : ℝ) = Real.exp (-CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z) :=
    fullWeight_density hD hψ hb β n z
  rw [hd]
  field_simp

end HotSpots.CoreParity
