import HotSpots.Heat.Continuity.NeumannHeatTransfer
import HotSpots.Barrel.HeatLift.OrdinaryNeumannHeatLift

/-! Transfer the ambient uniform profile limit through actual ordinary
Neumann heat on the same fixed domain, including time zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots

def continuousRestriction {X : Type*} [TopologicalSpace X] (D : Set X)
    (f : X → ℝ) : C(D, ℝ) := by
  classical
  exact if h : ContinuousOn f D then ⟨D.domRestrict f, h.restrict⟩ else 0

theorem continuousRestriction_apply {X : Type*} [TopologicalSpace X]
    {D : Set X} {f : X → ℝ} (h : ContinuousOn f D) (x : D) :
    continuousRestriction D f x = f x := by
  simp only [continuousRestriction, dif_pos h, ContinuousMap.coe_mk, Set.domRestrict_apply]

theorem continuousRestriction_tendsto {X I : Type*} [TopologicalSpace X]
    {D : Set X} [CompactSpace D] {l : Filter I}
    {f : I → X → ℝ} {phi : X → ℝ}
    (hcont : ∀ᶠ i in l, ContinuousOn (f i) D) (hphi : ContinuousOn phi D)
    (hlim : TendstoUniformlyOn f phi l D) :
    Tendsto (fun i => continuousRestriction D (f i)) l (𝓝 (continuousRestriction D phi)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hcont, Metric.tendstoUniformlyOn_iff.mp hlim (ε / 2) (half_pos hε)] with i hi he
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.dist_le (half_pos hε).le).mpr
  intro x
  rw [continuousRestriction_apply hi, continuousRestriction_apply hphi, dist_comm]
  exact (he x x.property).le

namespace OrdinaryNeumann

variable {d : ℕ} {D : Set (Space d)} (hd : 0 < d) (hD : IsBoundedConvexDomain D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

theorem profile_heat_transfer
    {I : Type*} {l : Filter I} {lambda : I → ℝ} {lambda0 : ℝ}
    {f : I → Space d → ℝ} {phi : Space d → ℝ}
    (hLambda : Tendsto lambda l (𝓝 lambda0))
    (hcont : ∀ᶠ i in l, ContinuousOn (f i) (closure D))
    (hphi : ContinuousOn phi (closure D))
    (hlim : TendstoUniformlyOn f phi l (closure D)) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun i (t : ℝ≥0) => Real.exp (lambda i * (t : ℝ)) •
        WeightedSobolev.continuousNeumannHeat (weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
          (zero_lipschitz D) (zero_convex hD) (zero_density D) t
          (continuousRestriction (closure D) (f i)))
      (fun t : ℝ≥0 => Real.exp (lambda0 * (t : ℝ)) •
        WeightedSobolev.continuousNeumannHeat (weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
          (zero_lipschitz D) (zero_convex hD) (zero_density D) t
          (continuousRestriction (closure D) phi)) l (Icc 0 T) := by
  exact WeightedSobolev.continuousNeumannHeat_exp_tendstoUniformlyOn
    (weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
    (zero_lipschitz D) (zero_convex hD) (zero_density D)
    hLambda (continuousRestriction_tendsto hcont hphi hlim) T

end OrdinaryNeumann
end HotSpots
