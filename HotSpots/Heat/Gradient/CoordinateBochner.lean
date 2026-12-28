import HotSpots.Heat.Gradient.DifferentiatedDiffusion
import HotSpots.Heat.Gradient.DiffusionSums

/-! The two coordinate Bochner identities, with every square and drift
derivative term retained. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {f : E → ℝ} {x : E}

def coordinateEnergy (e : ι → E) (f : E → ℝ) (x : E) : ℝ := ∑ i, directional (e i) f x ^ 2

theorem coordinate_bochner (e : ι → E) (b : ι → E → ℝ) (τ : E)
    (hf : ContDiffAt ℝ 3 f x) (hb : ∀ i, DifferentiableAt ℝ (b i) x)
    (heq : directional τ f =ᶠ[𝓝 x] diffusion e b f) :
    residual e b τ (coordinateEnergy e f) x =
      -2 * (∑ i, ∑ k, directional (e k) (directional (e i) f) x ^ 2) -
      2 * (∑ i, ∑ k, directional (e i) (b k) x * directional (e i) f x * directional (e k) f x) := by
  have hi (i : ι) : ContDiffAt ℝ 2 (directional (e i) f) x := directional_contDiffAt hf (by norm_num) (e i)
  change residual e b τ (fun y => ∑ i, directional (e i) f y ^ 2) x = _
  rw [residual_sum e b τ Finset.univ (fun i _ => (hi i).pow 2)]
  simp_rw [residual_square e b τ (hi _), differentiated_heat_residual e b τ _ hf hb heq]
  have hterm (i : ι) :
      2 * directional (e i) f x * (-(∑ k, directional (e i) (b k) x * directional (e k) f x)) -
        2 * ∑ k, directional (e k) (directional (e i) f) x ^ 2 =
      -2 * (∑ k, directional (e k) (directional (e i) f) x ^ 2) -
        2 * ∑ k, directional (e i) (b k) x * directional (e i) f x * directional (e k) f x := by
    have hw : directional (e i) f x * (∑ k, directional (e i) (b k) x * directional (e k) f x) =
        ∑ k, directional (e i) (b k) x * directional (e i) f x * directional (e k) f x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc
      _ = -2 * (directional (e i) f x * (∑ k, directional (e i) (b k) x * directional (e k) f x)) -
          2 * ∑ k, directional (e k) (directional (e i) f) x ^ 2 := by ring
      _ = _ := by rw [hw]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]

theorem heat_square_residual (e : ι → E) (b : ι → E → ℝ) (τ : E)
    (hf : ContDiffAt ℝ 2 f x) (heq : directional τ f x = diffusion e b f x) :
    residual e b τ (fun y => f y ^ 2) x = -2 * coordinateEnergy e f x := by
  rw [residual_square e b τ hf]
  simp only [residual, heq, sub_self, mul_zero, zero_sub, coordinateEnergy, neg_mul]

end HotSpots.ClassicalPDE
