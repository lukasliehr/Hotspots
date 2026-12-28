import HotSpots.Regularity.Extension.CompactGlobalFiniteDensity
import HotSpots.Regularity.Extension.FiniteUniformJetLimit
import HotSpots.Regularity.Extension.L2PointwiseIdentification

/-! The constructed finite smooth density and elementary coordinate estimate
give actual C^k representatives, with all derivatives bounded by the H^(d+k)
array norm and identified with their distributional L2 components. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeakArray
variable {d : ℕ} {K : Set (Space d)}

theorem compact_array_ck_limit (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : graph (univ : Set (Space d)) (d + k),
      (∀ᵐ x ∂volume.restrict univ, x ∉ K → scalarMap univ (d + k) u x = 0) →
      ∃ F : Space d → ℝ, ContDiff ℝ k F ∧ F =ᵐ[volume.restrict univ] scalarMap univ (d + k) u ∧
        (∀ w : List (Fin d), w.length ≤ k → Continuous (iteratedPartial F w) ∧
          (∀ x, ‖iteratedPartial F w x‖ ≤ C * ‖u‖)) ∧ HasCompactSupport F := by
  obtain ⟨S, hS, hdensity⟩ := compact_global_finite_density (m := d + k) hK
  refine ⟨Real.sqrt ((volume.restrict S).real univ), Real.sqrt_nonneg _, ?_⟩
  intro u hz
  obtain ⟨φ, hs, ht⟩ := hdensity u hz
  obtain ⟨F, hFcd, hFlim, hFzero⟩ := SmoothWeakArray.exists_ck_uniform_limit hS k φ hs ht.cauchySeq
  have hpoint (x : Space d) : Tendsto (fun j => φ j x) atTop (𝓝 (F x)) :=
    (hFlim [] (by simp)).tendsto_at x
  have hscalar := ((scalarMap univ (d + k)).continuous.tendsto u).comp ht
  have hAE : F =ᵐ[volume.restrict univ] scalarMap univ (d + k) u :=
    l2_pointwise_limit_ae hscalar (fun j => SmoothWeakArray.onArray_scalar_ae (φ j)) hpoint
  have hsupport : tsupport F ⊆ S := by
    apply closure_minimal ?_ hS.isClosed
    intro x hx
    by_contra hn
    exact hx (hFzero x hn)
  refine ⟨F, hFcd, hAE, ?_, hS.of_isClosed_subset isClosed_closure hsupport⟩
  intro w hw
  have huniform := hFlim w hw
  refine ⟨huniform.continuous (Eventually.of_forall fun j => ((φ j).iterateDirections w).smooth.continuous).frequently, ?_⟩
  intro x
  exact le_of_tendsto_of_tendsto ((huniform.tendsto_at x).norm) (ht.norm.const_mul _)
    (Eventually.of_forall fun j => SmoothWeakArray.iterated_norm_le hS (φ j) (hs j) w (by omega) x)

end HotSpots.WeakArray
