import HotSpots.Regularity.Elliptic.BoundaryFluxDifferenceIdentity
import HotSpots.Regularity.Elliptic.VectorDifferencePairing
import HotSpots.Regularity.BoundaryH2.BoundaryFluxEquation

/-! Tangential differentiation preserves the actual full H1 boundary test
equation. The proof passes the exact quotient identity to its strong L2 limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.BoundaryPDE
open Rectangles
variable {n : ℕ} {r R : ℝ}

theorem FluxEquation.tangent {W Z : Space (n + 1) → Space (n + 1)} {f : Space (n + 1) → ℝ}
    {DW : Fin (n + 1) → Space (n + 1) → Space (n + 1)} {Df : Space (n + 1) → Space (n + 1)}
    (heq : FluxEquation R W f) (hW : MemLp W 2 (volume.restrict (halfBox n R)))
    (hDW : ∀ i, HasH1Gradient (halfBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (W x)) (DW i))
    (hf : HasH1Gradient (halfBox n R) f Df) (hr : 0 < r) (hrR : r < R)
    (hZ : MemLp Z 2 (volume.restrict (halfBox n r))) (a : Fin (n + 1)) (ha : a ≠ Fin.last n)
    (hZa : ∀ i, (fun x => inner ℝ (EuclideanSpace.single i 1) (Z x)) =ᵐ[volume.restrict (halfBox n r)]
      (fun x => inner ℝ (DW i x) (EuclideanSpace.single a 1))) :
    FluxEquation r Z (fun x => inner ℝ (Df x) (EuclideanSpace.single a 1)) := by
  intro φ Dφ hφ hs
  have h₁ := halfBox_vector_pairing_tendsto hr hrR hW hDW hφ.2.1 hZ a ha hZa
  have h₂ := halfBox_raw_pairing_tendsto hr hrR hf hφ.1 a ha
  apply tendsto_nhds_unique h₁
  apply h₂.congr' ?_
  have habs : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [habs.eventually (gt_mem_nhds (sub_pos.mpr hrR))] with h hh
  exact (heq.difference_identity hW hf.1 hr (by linarith) hφ hs a ha).symm

theorem Solution.full_flux_equation {A : Coefficients n R} (z : Solution A) : FluxEquation R z.flux z.f := by
  intro φ Dφ hφ hs
  have he := z.equation φ Dφ hφ hs
  have hi₁ := L2Raw.integrable_inner z.principalFlux_memLp hφ.2.1
  have hi₂ := L2Raw.integrable_inner z.vector hφ.2.1
  simp only [Solution.flux, inner_sub_left]
  rw [integral_sub hi₁ hi₂]
  linarith

end HotSpots.BoundaryPDE
