import HotSpots.Heat.Semigroup.NeumannStepBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Almost-everywhere closed constraints pass to Lp limits through the
almost-everywhere convergent subsequence supplied by convergence in measure. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.OrderL2

open MeasureTheory Set Filter
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {p : ENNReal} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem ae_mem_iterate (T : Lp ℝ p μ → Lp ℝ p μ) (S : Set ℝ)
    (hT : ∀ f, (∀ᵐ x ∂μ, f x ∈ S) → ∀ᵐ x ∂μ, T f x ∈ S)
    (f : Lp ℝ p μ) (hf : ∀ᵐ x ∂μ, f x ∈ S) (n : ℕ) :
    ∀ᵐ x ∂μ, T^[n] f x ∈ S := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hT _ ih

theorem ae_mem_of_tendsto {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ}
    (hlim : Tendsto f atTop (𝓝 g)) {S : Set ℝ} (hS : IsClosed S)
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ∈ S) : ∀ᵐ x ∂μ, g x ∈ S := by
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hf] with x hx hfx
  exact hS.mem_of_tendsto hx (Eventually.of_forall fun n => hfx (ns n))

theorem nonneg_of_tendsto {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ}
    (hlim : Tendsto f atTop (𝓝 g))
    (hf : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x) : ∀ᵐ x ∂μ, 0 ≤ g x :=
  ae_mem_of_tendsto hlim isClosed_Ici hf

theorem lower_bound_of_tendsto {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ}
    (hlim : Tendsto f atTop (𝓝 g)) (a : ℝ)
    (hf : ∀ n, ∀ᵐ x ∂μ, a ≤ f n x) : ∀ᵐ x ∂μ, a ≤ g x :=
  ae_mem_of_tendsto hlim isClosed_Ici hf

theorem upper_bound_of_tendsto {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ}
    (hlim : Tendsto f atTop (𝓝 g)) (a : ℝ)
    (hf : ∀ n, ∀ᵐ x ∂μ, f n x ≤ a) : ∀ᵐ x ∂μ, g x ≤ a :=
  ae_mem_of_tendsto hlim isClosed_Iic hf

theorem norm_bound_of_tendsto {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ}
    (hlim : Tendsto f atTop (𝓝 g)) (B : ℝ)
    (hf : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B) : ∀ᵐ x ∂μ, ‖g x‖ ≤ B :=
  ae_mem_of_tendsto hlim (isClosed_le continuous_norm continuous_const) hf

end HotSpots.OrderL2
