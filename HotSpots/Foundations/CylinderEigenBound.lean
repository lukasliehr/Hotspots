import HotSpots.Foundations.NeumannEigenBound

/-! The same explicit eigenfunction bound for the actual mixed cylinder form. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B)) [IsFiniteMeasure (volume.restrict (domain A B))]
  (hK : volume.restrict (domain A B) ≠ 0)
  {a : Space (n + 1)} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
  (hinner : ball a r ⊆ domain A B) (houter : closure (domain A B) ⊆ closedBall a R)
  {ν : ℝ} {u : mixedSpace hA ho hb hc hn (W.normalize hK)}
  (hu : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn (W.normalize hK))
    (H := ScalarL2 (W.normalize hK)) (mixedInclusion hA ho hb hc hn (W.normalize hK)) ν u)

include hr hrR hinner houter hu in
theorem mixed_eigen_ae_norm_bound :
    ∀ᵐ x ∂(W.normalize hK).measure, ‖mixedInclusion hA ho hb hc hn (W.normalize hK) u x‖ ≤
      (Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ (((n + 1 : ℕ) : ℝ) / 4) *
        ‖mixedInclusion hA ho hb hc hn (W.normalize hK) u‖ := by
  apply OrderL2.eigen_ae_norm_bound_of_heat
    (T := fun t f => mixedHeat hA ho hb hc hn (W.normalize hK) t f)
  · exact_mod_cast Nat.succ_pos n
  · exact ConvexDomain.nashConstant_pos W hK hr hrR
  · apply hu.eigenvalue_nonneg
    rw [mixed_variational_energy hA ho hb hc hn (W.normalize hK) u u]
    exact energy_nonneg (W.normalize hK) u.val
  · intro t
    unfold mixedHeat
    apply Variational.heatOperator_eigenvector
    exact hu
  · intro t ht
    exact mixedHeat_two_infinity hA ho hb hc hn W hK hr hrR hinner houter t ht _

include hr hrR hinner houter hu in
theorem mixed_eigen_eLpNorm_bound :
    eLpNorm (mixedInclusion hA ho hb hc hn (W.normalize hK) u) (⊤ : ENNReal) (W.normalize hK).measure ≤
      ENNReal.ofReal ((Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ (((n + 1 : ℕ) : ℝ) / 4) *
        ‖mixedInclusion hA ho hb hc hn (W.normalize hK) u‖) :=
  OrderL2.eLpNorm_top_of_ae_norm_bound _ _
    (mixed_eigen_ae_norm_bound hA ho hb hc hn W hK hr hrR hinner houter hu)

include hr hrR hinner houter hu in
theorem mixed_eigen_memLp_top :
    MemLp (mixedInclusion hA ho hb hc hn (W.normalize hK) u) (⊤ : ENNReal) (W.normalize hK).measure :=
  OrderL2.memLp_top_of_ae_norm_bound _ _
    (mixed_eigen_ae_norm_bound hA ho hb hc hn W hK hr hrR hinner houter hu)

include hr hrR hinner houter hu in
theorem mixed_eigen_closure_max_bound {f : Space (n + 1) → ℝ}
    (hf : ContinuousOn f (closure (domain A B)))
    (hrep : mixedInclusion hA ho hb hc hn (W.normalize hK) u =ᵐ[(W.normalize hK).measure] f) :
    maxOn (closure (domain A B)) (fun x => ‖f x‖) ≤
      (Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ (((n + 1 : ℕ) : ℝ) / 4) *
        ‖mixedInclusion hA ho hb hc hn (W.normalize hK) u‖ := by
  apply continuous_closure_max_le (W.normalize hK) (domain_open ho) (domain_bounded hb)
    (domain_nonempty hA hn) _ hf hrep
  exact mixed_eigen_ae_norm_bound hA ho hb hc hn W hK hr hrR hinner houter hu

end HotSpots.Cylinder
