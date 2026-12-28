import HotSpots.Spectrum.Forms.WeightedResolvent

/-!
# Resolvents on closed subspaces containing the compact tests

Closedness is an explicit premise here. The later trace constructions must
prove it for their mixed spaces. Containment of compact tests suffices for
density of the scalar inclusion; no density in the H¹ norm is assumed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

def testPair (w : Weight K) (φ : Sobolev.Test K) : graph w :=
  graphEquiv w (Sobolev.ofHasH1Gradient (hasH1Gradient_test φ.smooth φ.compact))

/-- Weighted compact tests separate scalar L² functions. -/
theorem eq_zero_of_test_inner (w : Weight K) (hK : IsOpen K) (f : ScalarL2 w)
    (hf : ∀ φ : Sobolev.Test K, inner ℝ f (scalarMap w (testPair w φ)) = 0) :
    f = 0 := by
  let A : Sobolev.ScalarL2 K →L[ℝ] ScalarL2 w := (w.lpEquiv ℝ).toContinuousLinearMap
  have hA : A.adjoint f = 0 := by
    apply Sobolev.eq_zero_of_test_integrals hK
    intro φ
    let u := Sobolev.ofHasH1Gradient (hasH1Gradient_test (K := K) φ.smooth φ.compact)
    have hi : inner ℝ f (A (Sobolev.scalarMap K u)) = 0 := hf φ
    rw [← A.adjoint_inner_left, Sobolev.scalar_inner_integral] at hi
    convert hi using 1
    apply integral_congr_ae
    filter_upwards [Sobolev.scalar_ofHasH1Gradient
      (hasH1Gradient_test (K := K) φ.smooth φ.compact)] with x hx
    change Sobolev.scalarMap K u x = φ x at hx
    rw [hx, mul_comm]
  exact Variational.lift_eq_zero A (w.lpEquiv ℝ).surjective.denseRange f hA

abbrev subspaceScalarMap (w : Weight K) (V : Submodule ℝ (graph w)) :=
  (scalarMap w).comp V.subtypeL

theorem subspaceScalarMap_norm_le_one (w : Weight K) (V : Submodule ℝ (graph w)) :
    ‖subspaceScalarMap w V‖ ≤ 1 :=
  Variational.subspace_inclusion_norm_le_one (scalarMap w) (scalarMap_norm_le_one w) V

theorem subspaceScalarMap_injective (w : Weight K) (V : Submodule ℝ (graph w))
    (hK : IsOpen K) : Function.Injective (subspaceScalarMap w V) :=
  (scalarMap_injective w hK).comp Subtype.val_injective

theorem subspaceScalarMap_denseRange (w : Weight K) (V : Submodule ℝ (graph w))
    (hK : IsOpen K) (hV : IsClosed (V : Set (graph w)))
    (hTest : ∀ φ : Sobolev.Test K, testPair w φ ∈ V) :
    DenseRange (subspaceScalarMap w V) :=
  Variational.subspace_inclusion_denseRange (scalarMap w) (testPair w)
    (eq_zero_of_test_inner w hK) V hV hTest

theorem subspace_variational_energy (w : Weight K) (V : Submodule ℝ (graph w))
    (u v : V) :
    Variational.energy (subspaceScalarMap w V) u v = energy w u.val v.val := by
  change inner ℝ u.val v.val - inner ℝ (scalarMap w u.val) (scalarMap w v.val) = _
  rw [graph_inner, add_sub_cancel_left]

theorem subspace_energy_nonneg (w : Weight K) (V : Submodule ℝ (graph w)) (u : V) :
    0 ≤ Variational.energy (subspaceScalarMap w V) u u := by
  rw [subspace_variational_energy]
  exact energy_nonneg w u.val

/- The operator itself is `Variational.resolvent (subspaceScalarMap w V)`.
`Variational.exists_subspace_resolvent`, applied to `scalarMap w` and `testPair w`,
constructs it from the norm bound and `eq_zero_of_test_inner` above. The displayed
energy identities identify its form with the actual weighted gradient energy. -/

end HotSpots.WeightedSobolev
