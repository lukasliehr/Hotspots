import HotSpots.Foundations.WeightedTruncation

/-! Isometric identification of the actual spaces when their domains are equal. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D K : Set (Space d)} (h : D = K) (W : Weight D)

def Weight.castDomain : Weight K := h ▸ W

@[simp] theorem Weight.castDomain_measure : (W.castDomain h).measure = W.measure := by
  cases h
  rfl

@[simp] theorem Weight.castDomain_density : (W.castDomain h).density = W.density := by
  cases h
  rfl

def castScalar : ScalarL2 W ≃ₗᵢ[ℝ] ScalarL2 (W.castDomain h) := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

def castGraph : graph W ≃ₗᵢ[ℝ] graph (W.castDomain h) := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

theorem castScalar_apply (f : ScalarL2 W) (x : Space d) : castScalar h W f x = f x := by
  cases h
  rfl

theorem castGraph_scalar (u : graph W) :
    scalarMap (W.castDomain h) (castGraph h W u) = castScalar h W (scalarMap W u) := by
  cases h
  rfl

theorem castGraph_gradient_apply (u : graph W) (x : Space d) :
    gradientMap (W.castDomain h) (castGraph h W u) x = gradientMap W u x := by
  cases h
  rfl

theorem castGraph_energy (u v : graph W) :
    energy (W.castDomain h) (castGraph h W u) (castGraph h W v) = energy W u v := by
  cases h
  rfl

end HotSpots.WeightedSobolev
