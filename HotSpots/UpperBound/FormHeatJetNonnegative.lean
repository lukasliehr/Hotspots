import HotSpots.Heat.Semigroup.SpectralHeatTimeDerivative

/-! The actual heat lift identities use only nonnegativity of the constructed
spectral values. This formulation avoids unfolding concrete operator norms
when specializing to closed graph subspaces. -/
noncomputable section
set_option autoImplicit false
open Set
namespace HotSpots.Variational
open Spectral
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))

theorem heatJetLift_scalar_of_nonnegative (hμ : ∀ i, 0 ≤ formValue J s i)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) :
    J (heatJetLift J s k t f) = l2HeatJet s.basis (formValue J s) k t f := by
  apply basis_ext s.basis
  intro i
  change inner ℝ (resolvent J
    (l2HeatJet s.basis (formValue J s) k t f -
      l2HeatJet s.basis (formValue J s) (k + 1) t f)) (s.basis i) = _
  have he := (resolvent_symmetric J)
    (l2HeatJet s.basis (formValue J s) k t f -
      l2HeatJet s.basis (formValue J s) (k + 1) t f) (s.basis i)
  change inner ℝ (resolvent J _) (s.basis i) = inner ℝ _ (resolvent J (s.basis i)) at he
  rw [he, s.eigen, real_inner_smul_right, inner_sub_left,
    l2HeatJet_inner s.basis (formValue J s) hμ k ht,
    l2HeatJet_inner s.basis (formValue J s) hμ (k + 1) ht]
  have hf : heatJetFactor (k + 1) (formValue J s i) t =
      -(formValue J s i) * heatJetFactor k (formValue J s i) t := by
    unfold heatJetFactor
    rw [pow_succ]
    ring
  rw [hf]
  have hcoef : s.value i * (1 + formValue J s i) = 1 := by
    rw [one_add_formValue, mul_inv_cancel₀ (s.positive i).ne']
  calc
    _ = (s.value i * (1 + formValue J s i)) *
      (heatJetFactor k (formValue J s i) t * inner ℝ f (s.basis i)) := by ring
    _ = _ := by rw [hcoef, one_mul]

theorem heatJetLift_weak_of_nonnegative (hμ : ∀ i, 0 ≤ formValue J s i)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) (v : V) :
    energy J (heatJetLift J s k t f) v =
      -inner ℝ (l2HeatJet s.basis (formValue J s) (k + 1) t f) (J v) := by
  unfold energy
  rw [heatJetLift_scalar_of_nonnegative J s hμ k ht]
  change inner ℝ (lift J
    (l2HeatJet s.basis (formValue J s) k t f -
      l2HeatJet s.basis (formValue J s) (k + 1) t f)) v - _ = _
  rw [lift_variational, inner_sub_left]
  ring

end HotSpots.Variational
