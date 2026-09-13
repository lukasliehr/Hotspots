import HotSpots.Foundations.CylinderC1Multiplier
import HotSpots.Foundations.CylinderMixedWeightChange
import HotSpots.Foundations.WeightRatioIntegral
import HotSpots.Foundations.WeightRelativeDensity
import HotSpots.Foundations.RelativeL2Change

/-! Transport an arbitrary L2 weak source through an admissible C1 density change. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev

private theorem source_drift_energy_algebra {d : ℕ} (g g' v v' t b r : Space d) (s f f' : ℝ)
    (ht : t = s • v + f • r) (hg : g' = g) (hv : v = v') (hf : f = f') (hr : r = s • b) :
    inner ℝ g t = s * (inner ℝ g' v' + inner ℝ g' b * f') := by
  rw [ht, ← hg, hv, hf, hr]
  simp only [inner_add_right, real_inner_smul_right, smul_smul]
  ring

private theorem source_drift_scalar_algebra (a a' b b' t s : ℝ)
    (ht : t = s * b) (ha : a' = a) (hb : b = b') : a * t = s * (a' * b') := by
  rw [ht, ← ha, hb]
  ring

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W V : Weight (domain A B))

theorem mixed_weak_change_density_source {σ : Space (n + 1) → ℝ} {C D : ℝ}
    (hσ : ContDiffOn ℝ 1 σ (domain A B)) (hσc : ContinuousOn σ (closure (domain A B)))
    (hσb : ∀ᵐ z ∂W.measure, ‖σ z‖ ≤ C) (hσd : ∀ᵐ z ∂W.measure, ‖gradient σ z‖ ≤ D)
    (hdens : ∀ᵐ z ∂volume.restrict (domain A B), (V.density z : ℝ) = σ z * (W.density z : ℝ))
    (drift : Space (n + 1) → Space (n + 1))
    (hdrift : ∀ᵐ z ∂W.measure, gradient σ z = σ z • drift z)
    (u : mixedSpace hA ho hb hc hn W) (F : ScalarL2 W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = inner ℝ F (scalarMap W v.val))
    (hR : MemLp (fun z => inner ℝ (gradientMap V (changeWeight W V u.val) z) (drift z)) 2 V.measure)
    (v : mixedSpace hA ho hb hc hn V) :
    energy V (changeWeight W V u.val) v.val = inner ℝ (W.changeL2 V F) (scalarMap V v.val) -
      ∫ z, inner ℝ (gradientMap V (changeWeight W V u.val) z) (drift z) * scalarMap V v.val z ∂V.measure := by
  let w := changeMixedWeight hA ho hb hc hn V W v
  let t := c1MultiplyMixed hA ho hb hc hn W hσ hσb hσd hσc w
  let U := changeWeight W V u.val
  let R := fun z => inner ℝ (gradientMap V U z) (drift z)
  have hUs : W.changeL2 V F =ᵐ[W.measure] F :=
    W.ae_iff.mpr (V.ae_iff.mp (W.changeL2_ae V F))
  have hUg : gradientMap V U =ᵐ[W.measure] gradientMap W u.val :=
    W.ae_iff.mpr (V.ae_iff.mp (changeWeight_gradient_ae W V u.val))
  have hvs : scalarMap W w.val =ᵐ[W.measure] scalarMap V v.val := changeWeight_scalar_ae V W v.val
  have hvg : gradientMap W w.val =ᵐ[W.measure] gradientMap V v.val := changeWeight_gradient_ae V W v.val
  have he : energy W u.val t.val = energy V U v.val + ∫ z, R z * scalarMap V v.val z ∂V.measure := by
    rw [energy_integral, energy_integral]
    have hpoint : (fun z => inner ℝ (gradientMap W u.val z) (gradientMap W t.val z)) =ᵐ[W.measure]
        (fun z => σ z * (inner ℝ (gradientMap V U z) (gradientMap V v.val z) + R z * scalarMap V v.val z)) := by
      filter_upwards [c1Multiply_gradient hA ho hb hc hn W hσ hσb hσd w.val,
        hUg, hvs, hvg, hdrift] with z ht hU hvs hvg hd
      change gradientMap W t.val z = _ at ht
      exact source_drift_energy_algebra _ _ _ _ _ _ _ _ _ _ ht hU hvg hvs hd
    rw [integral_congr_ae hpoint, W.integral_mul_of_density_ratio V hdens]
    exact integral_add (L2.integrable_inner (𝕜 := ℝ) (gradientMap V U) (gradientMap V v.val))
      (hR.integrable_mul (Lp.memLp (scalarMap V v.val)))
  have hs : inner ℝ (F) (scalarMap W t.val) = inner ℝ ((W.changeL2 V F)) (scalarMap V v.val) := by
    calc
      _ = ∫ z, F z * scalarMap W t.val z ∂W.measure :=
        scalar_inner_integral W _ _
      _ = ∫ z, σ z * (W.changeL2 V F z * scalarMap V v.val z) ∂W.measure := by
        apply integral_congr_ae
        filter_upwards [c1Multiply_scalar hA ho hb hc hn W hσ hσb hσd w.val, hUs, hvs] with z ht hU hv
        change scalarMap W t.val z = _ at ht
        exact source_drift_scalar_algebra _ _ _ _ _ _ ht hU hv
      _ = ∫ z, W.changeL2 V F z * scalarMap V v.val z ∂V.measure := W.integral_mul_of_density_ratio V hdens _
      _ = _ := (scalar_inner_integral V _ _).symm
  have hh := hu t
  rw [he, hs] at hh
  change energy V U v.val = _
  linarith

end HotSpots.Cylinder
