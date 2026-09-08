import HotSpots.Foundations.CompactGlobalFiniteDensity
import HotSpots.Foundations.FiniteDerivativeUniformCauchy
import HotSpots.Foundations.L2PointwiseIdentification

/-! The elementary H^d bound constructs a bounded continuous representative
for every compactly supported global finite weak array. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakArray
variable {d m : ℕ} {K : Set (Space d)}

theorem compact_array_continuous_limit (hK : IsCompact K) (hm : d ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : graph (univ : Set (Space d)) m,
      (∀ᵐ x ∂volume.restrict univ, x ∉ K → scalarMap univ m u x = 0) →
      ∃ F : Space d → ℝ, Continuous F ∧ F =ᵐ[volume.restrict univ] scalarMap univ m u ∧
        (∀ x, ‖F x‖ ≤ C * ‖u‖) ∧ HasCompactSupport F := by
  obtain ⟨S, hS, hdensity⟩ := compact_global_finite_density (m := m) hK
  refine ⟨Real.sqrt ((volume.restrict S).real univ), Real.sqrt_nonneg _, ?_⟩
  intro u hz
  obtain ⟨φ, hs, ht⟩ := hdensity u hz
  obtain ⟨F, hFc, hFt, hFzero⟩ := SmoothWeakArray.exists_iterated_uniform_limit hS φ hs ht.cauchySeq [] (by simpa using hm)
  have hpoint (x : Space d) : Tendsto (fun j => φ j x) atTop (𝓝 (F x)) := hFt.tendsto_at x
  have hscalar := ((scalarMap univ m).continuous.tendsto u).comp ht
  have hAE : F =ᵐ[volume.restrict univ] scalarMap univ m u :=
    l2_pointwise_limit_ae hscalar (fun j => SmoothWeakArray.onArray_scalar_ae (φ j)) hpoint
  have hbound (x : Space d) : ‖F x‖ ≤ Real.sqrt ((volume.restrict S).real univ) * ‖u‖ := by
    exact le_of_tendsto_of_tendsto (hpoint x |>.norm) (ht.norm.const_mul _)
      (Eventually.of_forall fun j => SmoothWeakArray.norm_le hS (φ j) (hs j) hm x)
  have hsupport : tsupport F ⊆ S := by
    apply closure_minimal ?_ hS.isClosed
    intro x hx
    by_contra hn
    exact hx (hFzero x hn)
  exact ⟨F, hFc, hAE, hbound, hS.of_isClosed_subset isClosed_closure hsupport⟩

end HotSpots.WeakArray
