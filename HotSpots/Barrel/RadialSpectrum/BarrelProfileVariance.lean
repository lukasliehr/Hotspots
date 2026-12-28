import HotSpots.Barrel.RadialSpectrum.ProductProfileVariance
import HotSpots.Barrel.RadialSpectrum.BarrelUnitRadiusMultiplier
import HotSpots.Barrel.RadialSpectrum.BarrelRadialLimit

/-! The radial variance estimate on actual product L2 classes first
uses smooth representatives, and then passes by strong L2 convergence. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Barrel

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
  {p : ℕ} [NeZero p] (hp : 0 < p)

theorem profile_variance_of_smooth_sections (g B : Lp ℝ 2 (μ.prod (beta p)))
    {F b : α × ℝ → ℝ} (hg : g =ᵐ[μ.prod (beta p)] F) (hB : B =ᵐ[μ.prod (beta p)] b)
    (hs : ∀ x, ContDiff ℝ 1 (fun s => F (x, s)))
    (hd : ∀ x s, HasDerivAt (fun t => F (x, t)) (b (x, s)) s) :
    ‖g - ProductAverage.projection μ (beta p) g‖ ^ 2 ≤
      (4 / (p : ℝ) ^ 2) * ‖unitRadiusMultiplier μ hp B‖ ^ 2 := by
  rw [ProductAverage.remainder_norm_sq_variance, unitRadiusMultiplier_norm_sq,
    integral_prod _ (unitRadius_energy_integrable μ hp B), ← integral_const_mul]
  apply integral_mono_ae (ProductAverage.fiber_variance_integrable μ (beta p) g)
    ((unitRadius_energy_integrable μ hp B).integral_prod_left.const_mul _)
  filter_upwards [ProductAverage.memLp_sections μ (beta p) (Lp.memLp g),
    ProductAverage.memLp_sections μ (beta p) (Lp.memLp (unitRadiusMultiplier μ hp B)),
    Measure.ae_ae_of_ae_prod hg, Measure.ae_ae_of_ae_prod hB,
    Measure.ae_ae_of_ae_prod (unitRadiusMultiplier_ae μ hp B)] with x hg₂ hSB₂ hgx hBx hSBx
  have hsb : (fun s => unitRadiusMultiplier μ hp B (x, s)) =ᵐ[beta p] (fun s => s * b (x, s)) := by
    filter_upwards [hSBx, hBx] with s hs₁ hs₂
    exact hs₁.trans (congrArg (fun t => s * t) hs₂)
  rw [ProbabilityVariance.variance_congr hgx]
  have h := radial_variance_bound hp
    (fun a _ => (hs x).contDiffOn.absolutelyContinuousOnInterval (a := a) (b := 1))
    (fun _ _ => Eventually.of_forall fun s => (hd x s).deriv) (hg₂.ae_eq hgx) (hSB₂.ae_eq hsb)
  refine h.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hBx] with s hs'
  rw [hs']

theorem profile_variance_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {gs Bs : ι → Lp ℝ 2 (μ.prod (beta p))} {g B : Lp ℝ 2 (μ.prod (beta p))}
    (hg : Tendsto gs l (𝓝 g)) (hB : Tendsto Bs l (𝓝 B))
    (hseq : ∀ i, ‖gs i - ProductAverage.projection μ (beta p) (gs i)‖ ^ 2 ≤
      (4 / (p : ℝ) ^ 2) * ‖unitRadiusMultiplier μ hp (Bs i)‖ ^ 2) :
    ‖g - ProductAverage.projection μ (beta p) g‖ ^ 2 ≤
      (4 / (p : ℝ) ^ 2) * ‖unitRadiusMultiplier μ hp B‖ ^ 2 :=
  le_of_tendsto_of_tendsto
    ((hg.sub (((ProductAverage.projection μ (beta p)).continuous.tendsto g).comp hg)).norm.pow 2)
    (((((unitRadiusMultiplier μ hp).continuous.tendsto B).comp hB).norm.pow 2).const_mul _)
    (Eventually.of_forall hseq)

end HotSpots.Barrel
