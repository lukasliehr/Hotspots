import HotSpots.Regularity.BoundaryH2.WeakPartialH1MultiplierTest

/-! An actual bounded weak H1 coefficient with bounded weak gradient multiplies
the full H1 graph on a bounded open convex domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D : Set (Space d)}
  {f η : Space d → ℝ} {G H : Space d → Space d} {C M : ℝ}

theorem bounded_weak_mul (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty)
    (hf : HasH1Gradient D f G) (hη : HasH1Gradient D η H)
    (hηb : ∀ᵐ x ∂volume.restrict D, ‖η x‖ ≤ C)
    (hHb : ∀ᵐ x ∂volume.restrict D, ‖H x‖ ≤ M) :
    HasH1Gradient D (fun x => η x * f x) (fun x => η x • G x + f x • H x) := by
  have hfm : MemLp (fun x => η x * f x) 2 (volume.restrict D) := by
    simpa only [smul_eq_mul] using L2Composition.bounded_smul_memLp hη.1.1 hf.1 hηb
  have hGm := L2Composition.bounded_smul_memLp hη.1.1 hf.2.1 hηb
  have hHm := L2VectorMultiplier.memLp H hη.2.1.1 hHb hf.1
  refine ⟨hfm, hGm.add hHm, ?_⟩
  intro ψ hψ hcψ hsψ v
  let φ : Sobolev.Test D := ⟨ψ, hψ, hcψ, hsψ⟩
  have he := (hf.weakPartial v).h1_multiplier_test ho hb hc hn hη φ
  change (∫ x in D, η x * (f x * fderiv ℝ ψ x v + inner ℝ (G x) v * ψ x)) +
    (∫ x in D, inner ℝ (H x) ((f x * ψ x) • v)) = 0 at he
  have hS : MemLp (fun x => f x * fderiv ℝ ψ x v + inner ℝ (G x) v * ψ x)
      2 (volume.restrict D) :=
    (HasWeakPartial.test_mul_memLp (φ.direction v) hf.1).add
      (HasWeakPartial.test_mul_memLp φ (hf.2.1.inner_const v))
  have hT : MemLp (fun x => (f x * ψ x) • v) 2 (volume.restrict D) :=
    L2VectorMultiplier.memLp (fun _ => v) aestronglyMeasurable_const
      (Eventually.of_forall fun _ => le_rfl) (HasWeakPartial.test_mul_memLp φ hf.1)
  have h₁ := hη.1.integrable_mul hS
  have h₂ := L2Raw.integrable_inner hη.2.1 hT
  have hi₁ := hfm.integrable_mul (test_fderiv_memLp (K := D) hψ hcψ v)
  have hi₂ := ((hGm.add hHm).inner_const v).integrable_mul (test_memLp (K := D) hψ hcψ)
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply] at hi₁ hi₂ h₁ h₂
  have hz : (∫ x in D, (η x * f x) * fderiv ℝ ψ x v) +
      (∫ x in D, inner ℝ (η x • G x + f x • H x) v * ψ x) = 0 := by
    have hsum := integral_add hi₁ hi₂
    have htest := integral_add h₁ h₂
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply] at hsum htest
    rw [← hsum]
    rw [← htest] at he
    apply Eq.trans _ he
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (η x * f x) * fderiv ℝ ψ x v +
        inner ℝ (η x • G x + f x • H x) v * ψ x =
        η x * (f x * fderiv ℝ ψ x v + inner ℝ (G x) v * ψ x) +
        inner ℝ (H x) ((f x * ψ x) • v)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right]
      ring
  linarith

end HotSpots.HasH1Gradient
