import HotSpots.Sobolev.Cylinder.WeightedGraphIdentities

/-! Pairings of weighted graph elements expressed in their actual
unweighted representatives, with the required integrability. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure α} (W : BoundedWeight μ)

theorem inner_fromBase_integral (f g : Lp E 2 μ) :
    inner ℝ (W.fromBase E f) (W.fromBase E g) = ∫ z, inner ℝ (f z) (g z) ∂W.measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.fromBase_ae E f, W.fromBase_ae E g] with z hf hg
  rw [hf, hg]

theorem integrable_inner_base (f g : Lp E 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) W.measure := by
  have hf := W.memLp_iff.mpr (Lp.memLp f)
  have hg := W.memLp_iff.mpr (Lp.memLp g)
  exact (hf.norm.integrable_mul hg.norm).mono' (hf.1.inner hg.1)
    (Eventually.of_forall fun z => norm_inner_le_norm (f z) (g z))

end HotSpots.BoundedWeight

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K)

theorem scalar_inner_fromBase (u v : Sobolev.graph K) :
    inner ℝ (scalarMap W (fromBaseGraph W u)) (scalarMap W (fromBaseGraph W v)) =
      ∫ z, inner ℝ (Sobolev.scalarMap K u z) (Sobolev.scalarMap K v z) ∂W.measure :=
  W.inner_fromBase_integral (Sobolev.scalarMap K u) (Sobolev.scalarMap K v)

theorem energy_fromBase (u v : Sobolev.graph K) :
    energy W (fromBaseGraph W u) (fromBaseGraph W v) =
      ∫ z, inner ℝ (Sobolev.gradientMap K u z) (Sobolev.gradientMap K v z) ∂W.measure :=
  W.inner_fromBase_integral (Sobolev.gradientMap K u) (Sobolev.gradientMap K v)

theorem scalar_inner_toBase (u v : graph W) :
    (∫ z, inner ℝ (Sobolev.scalarMap K (toBaseGraph W u) z)
      (Sobolev.scalarMap K (toBaseGraph W v) z) ∂W.measure) =
        inner ℝ (scalarMap W u) (scalarMap W v) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalar_toBaseGraph_ae W u, scalar_toBaseGraph_ae W v] with z hu hv
  exact congrArg₂ (inner ℝ) hu hv

theorem energy_toBase (u v : graph W) :
    (∫ z, inner ℝ (Sobolev.gradientMap K (toBaseGraph W u) z)
      (Sobolev.gradientMap K (toBaseGraph W v) z) ∂W.measure) = energy W u v := by
  rw [energy_integral]
  apply integral_congr_ae
  filter_upwards [gradient_toBaseGraph_ae W u, gradient_toBaseGraph_ae W v] with z hu hv
  exact congrArg₂ (inner ℝ) hu hv

theorem graph_pairing_of_components {e : ℕ} {U : Set (Space e)} (V : Weight U)
    (c : ℝ) (u u' : graph W) (v v' : graph V)
    (hs : inner ℝ (scalarMap W u) (scalarMap W u') = c * inner ℝ (scalarMap V v) (scalarMap V v'))
    (he : energy W u u' = c * energy V v v') : inner ℝ u u' = c * inner ℝ v v' := by
  rw [graph_inner, graph_inner, hs, he, mul_add]

end HotSpots.WeightedSobolev
