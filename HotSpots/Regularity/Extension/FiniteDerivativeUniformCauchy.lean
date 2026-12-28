import HotSpots.Regularity.Extension.SmoothArrayPointwiseBound
import HotSpots.Regularity.Extension.SmoothTestAlgebra
import Mathlib.Topology.MetricSpace.Cauchy

/-! The elementary high-order bound makes all admissible ordinary derivatives
uniformly Cauchy whenever their smooth finite weak arrays are Cauchy. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology

namespace HotSpots.SmoothWeakArray
variable {d m : ℕ} {K : Set (Space d)}

theorem iterated_sub_norm_le (hK : IsCompact K) (φ ψ : Test d)
    (hφ : tsupport φ ⊆ K) (hψ : tsupport ψ ⊆ K) (w : List (Fin d)) (hw : w.length + d ≤ m) (x : Space d) :
    ‖φ.iterateDirections w x - ψ.iterateDirections w x‖ ≤
      Real.sqrt ((volume.restrict K).real univ) * ‖onArray univ m φ - onArray univ m ψ‖ := by
  have hs : tsupport (sub φ ψ) ⊆ K := (sub_tsupport φ ψ).trans (union_subset hφ hψ)
  have h := iterated_norm_le hK (sub φ ψ) hs w hw x
  rw [iterateDirections_sub, onArray_sub isOpen_univ] at h
  exact h

theorem iterated_uniformCauchy (hK : IsCompact K) (φ : ℕ → Test d) (hs : ∀ j, tsupport (φ j) ⊆ K)
    (hseq : CauchySeq (fun j => onArray univ m (φ j))) (w : List (Fin d)) (hw : w.length + d ≤ m) :
    UniformCauchySeqOn (fun j x => (φ j).iterateDirections w x) atTop (univ : Set (Space d)) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  let C := Real.sqrt ((volume.restrict K).real univ)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hp : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq (ε / (C + 1)) (div_pos hε hp)
  refine ⟨N, fun i hi j hj x _ => ?_⟩
  have hdist := hN i hi j hj
  have hh := iterated_sub_norm_le hK (φ i) (φ j) (hs i) (hs j) w hw x
  rw [dist_eq_norm] at hdist ⊢
  have hsmall : (C + 1) * ‖onArray univ m (φ i) - onArray univ m (φ j)‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hp).mp hdist
  change ‖(φ i).iterateDirections w x - (φ j).iterateDirections w x‖ < ε
  nlinarith [norm_nonneg (onArray univ m (φ i) - onArray univ m (φ j))]

theorem exists_iterated_uniform_limit (hK : IsCompact K) (φ : ℕ → Test d) (hs : ∀ j, tsupport (φ j) ⊆ K)
    (hseq : CauchySeq (fun j => onArray univ m (φ j))) (w : List (Fin d)) (hw : w.length + d ≤ m) :
    ∃ F : Space d → ℝ, Continuous F ∧ TendstoUniformly (fun j x => (φ j).iterateDirections w x) F atTop ∧
      ∀ x ∉ K, F x = 0 := by
  have hc := iterated_uniformCauchy hK φ hs hseq w hw
  let F : Space d → ℝ := fun x => limUnder atTop (fun j => (φ j).iterateDirections w x)
  have ht (x : Space d) : Tendsto (fun j => (φ j).iterateDirections w x) atTop (𝓝 (F x)) :=
    (hc.cauchySeq (mem_univ x)).tendsto_limUnder
  have huni : TendstoUniformly (fun j x => (φ j).iterateDirections w x) F atTop :=
    tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto (fun x _ => ht x))
  refine ⟨F, huni.continuous (Eventually.of_forall fun j => ((φ j).iterateDirections w).smooth.continuous).frequently, huni, ?_⟩
  intro x hx
  apply tendsto_nhds_unique (ht x)
  have he : ∀ j, (φ j).iterateDirections w x = 0 := fun j =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs j ((φ j).iterateDirections_tsupport w h)))
  simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end HotSpots.SmoothWeakArray
