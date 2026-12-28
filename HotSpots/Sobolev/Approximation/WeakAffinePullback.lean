import HotSpots.Sobolev.Approximation.AffineMeasure

/-! Distributional gradients under a nonsingular affine contraction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.ConvexDomain

variable {d : ℕ}

theorem homothety_contDiff (a : Space d) (t : ℝ) : ContDiff ℝ ∞ (homothety a t) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul t)

theorem homothety_hasFDerivAt (a : Space d) (t : ℝ) (x : Space d) :
    HasFDerivAt (homothety a t) (t • ContinuousLinearMap.id ℝ (Space d)) x := by
  convert (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a using 1 <;> rfl

theorem fderiv_homothety_comp {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : Space d) (t : ℝ) (x v : Space d) :
    fderiv ℝ (φ ∘ homothety a t) x v = t * fderiv ℝ φ (homothety a t x) v := by
  rw [fderiv_comp x (hφ.differentiable (by norm_num)).differentiableAt
    (homothety_hasFDerivAt a t x).differentiableAt,
    (homothety_hasFDerivAt a t x).fderiv]
  simp

end ConvexDomain

open ConvexDomain

theorem HasH1Gradient.affine_pullback {d : ℕ} {K : Set (Space d)}
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G)
    (a : Space d) {t : ℝ} (ht : t ≠ 0) :
    HasH1Gradient (homothety a t ⁻¹' K) (f ∘ homothety a t)
      (fun x => t • G (homothety a t x)) := by
  refine ⟨memLp_homothety_preimage a ht hf.1,
    (memLp_homothety_preimage a ht hf.2.1).const_smul t, ?_⟩
  intro φ hφ hcφ hsφ v
  let ψ := φ ∘ homothety a t⁻¹
  have hs : ContDiff ℝ ∞ ψ := hφ.comp (homothety_contDiff a t⁻¹)
  have hc : HasCompactSupport ψ :=
    hcφ.comp_homeomorph (homothetyHomeomorph a (inv_ne_zero ht))
  have hψ : tsupport ψ ⊆ K := by
    intro y hy
    have hi := tsupport_comp_subset_preimage φ (homothety_continuous a t⁻¹) hy
    have hj := hsφ hi
    change homothety a t (homothety a t⁻¹ y) ∈ K at hj
    have hi := homothety_inverse a (inv_ne_zero ht) y
    rw [inv_inv] at hi
    rwa [hi] at hj
  have heq (x : Space d) : ψ (homothety a t x) = φ x := by
    dsimp [ψ]
    rw [homothety_inverse a ht]
  have hd (x : Space d) :
      fderiv ℝ ψ (homothety a t x) v = t⁻¹ * fderiv ℝ φ x v := by
    dsimp only [ψ]
    rw [fderiv_homothety_comp hφ, homothety_inverse a ht]
  have hleft : (∫ x in homothety a t ⁻¹' K,
      f (homothety a t x) * fderiv ℝ φ x v) =
      t * jacobian d t * ∫ y in K, f y * fderiv ℝ ψ y v := by
    calc
      _ = ∫ x in homothety a t ⁻¹' K,
          t * (f (homothety a t x) * fderiv ℝ ψ (homothety a t x) v) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [hd]
          field_simp
      _ = _ := by
        rw [integral_const_mul, integral_homothety_preimage a ht K (fun y => f y * fderiv ℝ ψ y v)]
        simp only [smul_eq_mul, mul_assoc]
  have hright : (∫ x in homothety a t ⁻¹' K,
      inner ℝ (t • G (homothety a t x)) v * φ x) =
      t * jacobian d t * ∫ y in K, inner ℝ (G y) v * ψ y := by
    calc
      _ = ∫ x in homothety a t ⁻¹' K,
          t * (inner ℝ (G (homothety a t x)) v * ψ (homothety a t x)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [heq]
          simp [real_inner_smul_left, mul_assoc]
      _ = _ := by
        rw [integral_const_mul, integral_homothety_preimage a ht K (fun y => inner ℝ (G y) v * ψ y)]
        simp only [smul_eq_mul, mul_assoc]
  change (∫ x in homothety a t ⁻¹' K, f (homothety a t x) * fderiv ℝ φ x v) = _
  rw [hleft, hright, hf.2.2 ψ hs hc hψ v]
  ring

end HotSpots
