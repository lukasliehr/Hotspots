import HotSpots.Spectrum.Forms.CompactFormSpectrum
import HotSpots.Heat.Semigroup.StepResolvent
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.LiminfLimsup

/-! Recover actual form membership and energy bounds from convergent scalar coefficients. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) (hi : Function.Injective J)
  (s : CompactSpectrum.OrderedData (resolvent J))

include hJ hi s

theorem finite_energy_le (S : Finset ℕ) (u : V) :
    (∑ i ∈ S, formValue J s i * (inner ℝ (J u) (s.basis i)) ^ 2) ≤ energy J u u := by
  have hs := energy_series J s hi u
  exact (Summable.sum_le_tsum S (fun i _ => mul_nonneg (formValue_nonneg J s hJ i) (sq_nonneg _)) hs.summable).trans_eq hs.tsum_eq

theorem scalar_limit_energy {v : ℕ → V} {f : H} {L : ℝ}
    (hv : Tendsto (fun j => J (v j)) atTop (𝓝 f))
    (henergy : Tendsto (fun j => energy J (v j) (v j)) atTop (𝓝 L)) :
    ∃ u : V, J u = f ∧ energy J u u ≤ L := by
  have hpos (i : ℕ) : 0 ≤ formValue J s i * (inner ℝ f (s.basis i)) ^ 2 :=
    mul_nonneg (formValue_nonneg J s hJ i) (sq_nonneg _)
  have hfinite (S : Finset ℕ) :
      (∑ i ∈ S, formValue J s i * (inner ℝ f (s.basis i)) ^ 2) ≤ L := by
    have hlim : Tendsto (fun j => ∑ i ∈ S, formValue J s i * (inner ℝ (J (v j)) (s.basis i)) ^ 2)
        atTop (𝓝 (∑ i ∈ S, formValue J s i * (inner ℝ f (s.basis i)) ^ 2)) :=
      tendsto_finsetSum _ (fun i _ => (hv.inner tendsto_const_nhds).pow 2 |>.const_mul (formValue J s i))
    exact le_of_tendsto_of_tendsto' hlim henergy (fun j => finite_energy_le J hJ hi s S (v j))
  have hsE := summable_of_sum_le hpos hfinite
  have hsF : Summable (fun i => (inner ℝ f (s.basis i)) ^ 2) := by
    have h := s.basis.hasSum_inner_mul_inner f f
    simpa only [real_inner_comm f (s.basis _), ← pow_two, real_inner_self_eq_norm_sq] using h.summable
  have hform : Summable (fun i => (1 + formValue J s i) * (inner ℝ f (s.basis i)) ^ 2) := by
    simpa only [Pi.add_apply, add_mul, one_mul] using hsF.add hsE
  obtain ⟨u, hu⟩ := (form_domain_iff J s hi f).mpr hform
  refine ⟨u, hu, ?_⟩
  have he := energy_series J s hi u
  rw [hu] at he
  exact he.tsum_eq.symm.trans_le (Real.tsum_le_of_sum_le hpos hfinite)

end HotSpots.Variational
