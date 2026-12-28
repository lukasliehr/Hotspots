import HotSpots.Regularity.BoundaryH2.WeakPartialReverse
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity
import HotSpots.Regularity.BoundaryH2.L2RawPairingLimits
import HotSpots.Sobolev.Calculus.LocalC1Multiplier

/-! A weak partial can be tested against an H1 coefficient times a compact
smooth test. Density is applied to the coefficient, only in H1. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {v : Space d} {f g η : Space d → ℝ}
  {Hη : Space d → Space d}

theorem test_mul_memLp (φ : Sobolev.Test D) {f : Space d → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) : MemLp (fun x => f x * φ x) 2 (volume.restrict D) := by
  obtain ⟨C, hb⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
  simpa only [smul_eq_mul, mul_comm] using L2Composition.bounded_smul_memLp
    φ.smooth.continuous.aestronglyMeasurable hf (Eventually.of_forall hb)

theorem h1_multiplier_test (h : HasWeakPartial D v f g)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (hη : HasH1Gradient D η Hη) (φ : Sobolev.Test D) :
    (∫ x in D, η x * (f x * fderiv ℝ φ x v + g x * φ x)) +
      (∫ x in D, inner ℝ (Hη x) ((f x * φ x) • v)) = 0 := by
  let S := fun x => f x * fderiv ℝ φ x v + g x * φ x
  let T := fun x => (f x * φ x) • v
  have hS : MemLp S 2 (volume.restrict D) :=
    (test_mul_memLp (φ.direction v) h.1).add (test_mul_memLp φ h.2.1)
  have hT : MemLp T 2 (volume.restrict D) :=
    L2VectorMultiplier.memLp (fun _ => v) aestronglyMeasurable_const
      (Eventually.of_forall fun _ => le_rfl) (test_mul_memLp φ h.1)
  have hsmooth (ζ : Space d → ℝ) (hζ : ContDiff ℝ ∞ ζ)
      (hζw : HasH1Gradient D ζ (gradient ζ)) :
      (∫ x in D, ζ x * S x) + (∫ x in D, inner ℝ (gradient ζ x) (T x)) = 0 := by
    let ψ : Sobolev.Test D := ⟨ζ * (φ : Space d → ℝ), hζ.mul φ.smooth,
      φ.compact.mul_left, tsupport_mul_subset_right.trans φ.supported⟩
    have hl := h.1.integrable_mul (test_fderiv_memLp (K := D) ψ.smooth ψ.compact v)
    have hr := h.2.1.integrable_mul (test_memLp (K := D) ψ.smooth ψ.compact)
    have hi₁ := hζw.1.integrable_mul hS
    have hi₂ := L2Raw.integrable_inner hζw.2.1 hT
    have hs₁ := integral_add hi₁ hi₂
    have hs₂ := integral_add hl hr
    simp only [Pi.mul_apply] at hs₁ hs₂
    rw [← hs₁]
    calc
      _ = ∫ x in D, f x * fderiv ℝ ψ x v + g x * ψ x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change ζ x * (f x * fderiv ℝ φ x v + g x * φ x) +
            inner ℝ (gradient ζ x) ((f x * φ x) • v) =
              f x * fderiv ℝ (ζ * (φ : Space d → ℝ)) x v + g x * (ζ x * φ x)
          rw [fderiv_mul (hζ.differentiable (by simp) x) (φ.smooth.differentiable (by simp) x),
            real_inner_smul_right, inner_gradient_left]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
      _ = _ := by rw [hs₂, h.2.2 ψ]; ring
  obtain ⟨ζ, hζ, ht₁, ht₂⟩ := Sobolev.exists_smooth_approximation ho hb hc hn hη
  have hlim := (L2Raw.integral_mul_tendsto (fun i => (hζ i).2.2.1) hη.1 hS ht₁).add
    (L2Raw.integral_inner_tendsto (fun i => (hζ i).2.2.2.1) hη.2.1 hT ht₂)
  apply tendsto_nhds_unique hlim
  convert (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
  funext i
  exact hsmooth (ζ i) (hζ i).1 (hζ i).2.2

end HotSpots.HasWeakPartial
