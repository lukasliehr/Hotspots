import HotSpots.Regularity.Elliptic.InteriorFluxDifferenceIdentity
import HotSpots.Regularity.Elliptic.InteriorDifferencePairing
import HotSpots.Regularity.Elliptic.InteriorFluxData

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.InteriorPDE
open Rectangles
variable {n : ℕ} {r R : ℝ}

theorem FluxEquation.tangent {W Z : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    {DW : Fin (n + 1) → Space (n + 1) → Space (n + 1)} {Df : Space (n + 1) → Space (n + 1)}
    (heq : FluxEquation R W f) (hW : MemLp W 2 (volume.restrict (interiorBox n R)))
    (hDW : ∀ i, HasH1Gradient (interiorBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (W x)) (DW i))
    (hf : HasH1Gradient (interiorBox n R) f Df) (hr : 0 < r) (hrR : r < R)
    (hZ : MemLp Z 2 (volume.restrict (interiorBox n r))) (a : Fin (n + 1))
    (hZa : ∀ i, (fun x => inner ℝ (EuclideanSpace.single i 1) (Z x)) =ᵐ[volume.restrict (interiorBox n r)]
      (fun x => inner ℝ (DW i x) (EuclideanSpace.single a 1))) :
    FluxEquation r Z (fun x => inner ℝ (Df x) (EuclideanSpace.single a 1)) := by
  intro φ Dφ hφ hs
  have h₁ := fullBox_vector_pairing_tendsto hr hrR hW hDW hφ.2.1 hZ a hZa
  have h₂ := fullBox_raw_pairing_tendsto hr hrR hf hφ.1 a
  apply tendsto_nhds_unique h₁
  apply h₂.congr' ?_
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [habs.eventually (gt_mem_nhds (sub_pos.mpr hrR))] with h hh
  exact (heq.difference_identity hW hf.1 hr (by linarith) hφ hs a).symm

theorem Solution.full_flux_equation {A : Coefficients n R} (z : Solution A) : FluxEquation R z.flux z.f := by
  intro φ Dφ hφ hs
  have he := z.equation φ Dφ hφ hs
  have hi₁ := L2Raw.integrable_inner z.principalFlux_memLp hφ.2.1
  have hi₂ := L2Raw.integrable_inner z.vector hφ.2.1
  simp only [Solution.flux, inner_sub_left]
  rw [integral_sub hi₁ hi₂]
  linarith

end HotSpots.InteriorPDE
