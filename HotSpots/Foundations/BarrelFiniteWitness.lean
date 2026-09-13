import HotSpots.Foundations.BarrelLimitRatio

/-! The actual barrel family gives the original simple-first witness in every sufficiently large fiber dimension. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots

theorem simple_first_congr_ae {d : ℕ} {D : Set (Space d)} (ho : IsOpen D)
    {mu : ℝ} {f g : Space d → ℝ} (hf : IsSimpleFirstNeumannEigenfunction D mu f)
    (he : f =ᵐ[volume.restrict D] g) : IsSimpleFirstNeumannEigenfunction D mu g := by
  obtain ⟨u, hu, hrep⟩ := (Sobolev.isSimpleFirstNeumannEigenfunction_iff ho).mp hf
  exact (Sobolev.isSimpleFirstNeumannEigenfunction_iff ho).mpr ⟨u, hu, hrep.trans he⟩

namespace FiniteWeightedBase
open WeightedSobolev Barrel Barrel.PolynomialBase HeatLiftComparisonData
variable {T r : ℝ} (W : FiniteWeightedBase T r) (hT : 0 < T)
local instance witnessBaseCompact : CompactSpace (closure W.domain) :=
  isCompact_iff_compactSpace.mp W.base.domain.2.2.1.isCompact_closure
local instance witnessBaseFinite : IsFiniteMeasure (volume.restrict W.domain) :=
  bounded_domain_finite W.base.domain.2.2.1
include hT

theorem eventual_barrel_witness :
    ∀ᶠ p : ℕ in atTop,
      ∃ (K : Set (Space (W.dimension + p))) (mu : ℝ) (f : Space (W.dimension + p) → ℝ),
        IsBoundedConvexDomain K ∧ IsSimpleFirstNeumannEigenfunction K mu f ∧
        ContinuousOn f (closure K) ∧ r < HS K f := by
  have hsep : 2 * T * W.base.value < 1 := by nlinarith [W.separation]
  obtain ⟨A, U, h1, h2, h3, h4, h5, h6, h7, hratio⟩ :=
    W.base.actual_uniform_heat_lift hT hsep W.u W.eigen W.unit W.simple W.phi W.continuous W.represents
  let H := actualHeatLiftData W.base hT A U W.continuous
  have hr : r < H.limitRatio := by
    rw [W.actual_limit_ratio hT A U]
    exact W.heat_ratio
  have hgood := ((tendsto_add_atTop_nat U.start).eventually (W.base.actual_simple A)).and
    (hratio.eventually (lt_mem_nhds hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  filter_upwards [eventually_ge_atTop (A.tail.start + U.start + N)] with p hp
  let j := p - (A.tail.start + U.start)
  have hj : N ≤ j := by dsimp [j]; omega
  have heqp : A.tail.family.p (j + U.start) = p := by
    change A.tail.start + (j + U.start) = p
    dsimp [j]
    omega
  rw [← heqp]
  let q := j + U.start
  let K := Barrel.domain (A.tail.family.p q) W.domain (A.tail.family.R q)
  let f := (U.profile j).full
  have hK : IsBoundedConvexDomain K :=
    W.base.barrel_domain hT (A.tail.family.p q) (A.tail.family.p_pos q) (A.tail.large q)
  have hrep : scalarMap (A.tail.family.weight q) (A.data.eigenfunction q) =ᵐ[volume.restrict K] f :=
    (A.tail.family.weight q).ae_iff.mp (U.profile j).full_rep
  have hsimple := simple_first_congr_ae hK.2.1 (hN j hj).1 hrep
  refine ⟨K, A.tail.family.value q, f, hK, hsimple,
    (U.profile j).full_lipschitz.continuous.continuousOn, ?_⟩
  have hmax := actual_maxima_identification W.base hT A U W.continuous j
  change r < maxOn (closure K) f / maxOn (frontier K) f
  unfold maxOn
  rw [hmax.1, hmax.2]
  exact (hN j hj).2

end FiniteWeightedBase
end HotSpots
