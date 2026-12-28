import HotSpots.Wings.SpectralLimit.FormEnergyLowerSemicontinuity
import Mathlib.Topology.Sequences

/-! A bounded form sequence has a strong scalar subsequence realizing the original energy lower limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped Topology

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem compact_scalar_subsequence (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (hi : Function.Injective J)
    (hc : IsCompactOperator J) (s : CompactSpectrum.OrderedData (resolvent J))
    (v : ℕ → V) {R : ℝ} (hR : ∀ j, ‖v j‖ ≤ R) :
    ∃ u : V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => J (v (φ j))) atTop (𝓝 (J u)) ∧
      Tendsto (fun j => energy J (v (φ j)) (v (φ j))) atTop
        (𝓝 (liminf (fun j => energy J (v j) (v j)) atTop)) ∧
      energy J u u ≤ liminf (fun j => energy J (v j) (v j)) atTop := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hE0 (j : ℕ) : 0 ≤ energy J (v j) (v j) := energy_nonneg_of_inclusion J hJ (v j)
  have hE1 (j : ℕ) : energy J (v j) (v j) ≤ R ^ 2 := by
    unfold energy
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hR j) 2)
  obtain ⟨q, hqE, hq⟩ := exists_seq_tendsto_liminf
    (isCoboundedUnder_ge_of_le atTop hE1) (isBoundedUnder_of ⟨0, hE0⟩)
  obtain ⟨ψ, hψ, hqψ⟩ := strictMono_subseq_of_tendsto_atTop hq
  have hb : Bornology.IsBounded (range (fun j => v (q (ψ j)))) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨R, fun x hx => by obtain ⟨j, rfl⟩ := hx; exact hR _⟩
  have hcompact : IsCompact (closure (J '' range (fun j => v (q (ψ j))))) :=
    (show IsCompactOperator J.toLinearMap from hc).isCompact_closure_image_of_bounded hb
  obtain ⟨f, _, θ, hθ, hlim⟩ := hcompact.tendsto_subseq
    (fun j => subset_closure (mem_image_of_mem J (mem_range_self j)))
  have hlimE := (hqE.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop
  have hlim' : Tendsto (fun j => J (v (q (ψ (θ j)))) ) atTop (𝓝 f) := hlim
  have hlimE' : Tendsto (fun j => energy J (v (q (ψ (θ j)))) (v (q (ψ (θ j))))) atTop
      (𝓝 (liminf (fun j => energy J (v j) (v j)) atTop)) := hlimE
  obtain ⟨u, hu, henergy⟩ := scalar_limit_energy J hJ hi s hlim' hlimE'
  exact ⟨u, fun j => q (ψ (θ j)), hqψ.comp hθ, hu ▸ hlim', hlimE', henergy⟩

end HotSpots.Variational
