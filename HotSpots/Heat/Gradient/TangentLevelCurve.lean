import HotSpots.Heat.Approximation.RegularLevelGraph
import HotSpots.Heat.Gradient.GradientDifferential

/-! Every tangent vector at a regular smooth level is the velocity of an
actual smooth curve in that level, constructed from the implicit graph. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.NormalCoordinates
variable {d : ℕ} {q : Space d → ℝ} {x v : Space d} {c : ℝ}

theorem tangent_level_curve (hq : ContDiff ℝ ∞ q) (hx : q x = c)
    (hg : gradient q x ≠ 0) (hv : inner ℝ (gradient q x) v = 0) :
    ∃ γ : ℝ → Space d, γ 0 = x ∧ ContDiffAt ℝ ∞ γ 0 ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), q (γ t) = c := by
  let n := unitNormal (gradient q x)
  have hvn : inner ℝ n v = 0 := by
    change inner ℝ (‖gradient q x‖⁻¹ • gradient q x) v = 0
    rw [real_inner_smul_left, hv, mul_zero]
  let V : tangent n := ⟨v, hvn⟩
  obtain ⟨ψ, hψ0, hψ, _, hlevel⟩ := regular_level_graph hq x hg
  let θ : ℝ → ℝ := fun t => ψ (t • V)
  let A : ℝ := (fderiv ℝ ψ 0) V
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • V) := by
    simpa only [zero_smul] using (hψ.differentiableAt (by simp)).hasFDerivAt
  have hθ : HasDerivAt θ A 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • V) V 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const V
    exact hψ'.comp_hasDerivAt 0 hlin
  have hθ0 : θ 0 = 0 := by simp only [θ, zero_smul, hψ0]
  let γ : ℝ → Space d := fun t => x + t • v + θ t • n
  have hγ0 : γ 0 = x := by simp only [γ, zero_smul, add_zero, hθ0]
  have hγ : HasDerivAt γ (v + A • n) 0 := by
    have hh := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).add (hθ.smul_const n)
    change HasDerivAt (fun t => x + t • v + θ t • n) ((1 : ℝ) • v + A • n) 0 at hh
    simpa only [one_smul] using hh
  have ht : Tendsto (fun t : ℝ => t • V) (𝓝 0) (𝓝 0) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const V).continuousAt.tendsto)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), q (γ t) = c := by
    filter_upwards [ht.eventually hlevel] with t ht
    simpa only [Submodule.coe_smul, hx] using ht
  have hq' : HasFDerivAt q (fderiv ℝ q x) (γ 0) := by
    rw [hγ0]
    exact ((hq.differentiable (by simp)) x).hasFDerivAt
  have hzero : (fderiv ℝ q x) (v + A • n) = 0 := by
    have hconst := (hq'.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
      (he.mono (fun t ht => ht.symm))
    exact hconst.unique (hasDerivAt_const (0 : ℝ) c)
  have hA : A = 0 := by
    rw [map_add, map_smul, ← inner_gradient_left, hv, zero_add, ← inner_gradient_left] at hzero
    change A * inner ℝ (gradient q x) (unitNormal (gradient q x)) = 0 at hzero
    rw [inner_unitNormal hg] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right (norm_ne_zero_iff.mpr hg)
  refine ⟨γ, hγ0, ?_, ?_, he⟩
  · have hθc : ContDiffAt ℝ ∞ θ 0 := by
      have hψc : ContDiffAt ℝ ∞ ψ ((0 : ℝ) • V) := by simpa using hψ
      exact hψc.comp 0 (contDiffAt_id.smul contDiffAt_const)
    exact (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add
      (hθc.smul contDiffAt_const)
  · simpa only [hA, zero_smul, add_zero] using hγ

end HotSpots.NormalCoordinates
