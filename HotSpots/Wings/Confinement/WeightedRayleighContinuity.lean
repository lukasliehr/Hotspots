import HotSpots.Sobolev.Cylinder.WeightedGraphIdentities
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {U : Set (Space d)} (W : Weight U)

theorem scalar_pair_norm_sq {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient U f G) :
    ‖scalarMap W (ofHasH1Gradient W hf)‖ ^ 2 = ∫ z, f z ^ 2 ∂W.measure := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [scalar_ofHasH1Gradient W hf] with z hz
  rw [hz, Real.norm_eq_abs, sq_abs]

theorem pair_energy {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient U f G) :
    energy W (ofHasH1Gradient W hf) (ofHasH1Gradient W hf) = ∫ z, ‖G z‖ ^ 2 ∂W.measure := by
  rw [energy, real_inner_self_eq_norm_sq, BoundedWeight.l2_norm_sq_integral]
  exact integral_congr_ae ((gradient_ofHasH1Gradient W hf).mono fun z hz => congrArg (fun v : Space d => ‖v‖ ^ 2) hz)

theorem eigen_rayleigh {lam : ℝ} {u : graph W} (hu : IsFormEigenfunction W lam u) :
    energy W u u / ‖scalarMap W u‖ ^ 2 = lam := by
  have h := (variational_energy W u u).symm.trans (hu.2 u)
  rw [real_inner_self_eq_norm_sq] at h
  rw [h, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu.1))]

theorem rayleigh_tendsto {ι : Type*} {l : Filter ι} {v : ι → graph W} {u : graph W} {lam : ℝ}
    (hv : Tendsto v l (𝓝 u)) (hu : IsFormEigenfunction W lam u) :
    Tendsto (fun j => energy W (v j) (v j) / ‖scalarMap W (v j)‖ ^ 2) l (𝓝 lam) := by
  have he := ((continuous_energy W).tendsto (u, u)).comp (hv.prodMk_nhds hv)
  have hs := (((scalarMap W).continuous.tendsto u).comp hv).norm.pow 2
  have ht := he.div hs (pow_ne_zero _ (norm_ne_zero_iff.mpr hu.1))
  change Tendsto (fun j => energy W (v j) (v j) / ‖scalarMap W (v j)‖ ^ 2) l
    (𝓝 (energy W u u / ‖scalarMap W u‖ ^ 2)) at ht
  rwa [eigen_rayleigh W hu] at ht

end HotSpots.WeightedSobolev
