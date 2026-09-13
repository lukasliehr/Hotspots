import HotSpots.Foundations.BarrelFiniteWitness
import HotSpots.Foundations.AnalyticFiniteBase
import HotSpots.Foundations.GaussianUpperLimit
import HotSpots.Assembly.Arithmetic

/-! The actual finite base and all subsequent barrel dimensions prove the original lower conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots

theorem analytic_lower_conclusion :
    ∀ η : ℝ, 0 < η →
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
        ∃ (K : Set (Space d)) (μ₁ : ℝ) (u : Space d → ℝ),
          IsBoundedConvexDomain K ∧
          IsSimpleFirstNeumannEigenfunction K μ₁ u ∧
          ContinuousOn u (closure K) ∧
          HS K u > Real.sqrt (Real.exp 1) - η := by
  intro η hη
  have hlam2 : IntervalBaseline.eigenvalue < 2 :=
    IntervalBaseline.eigenvalue_bounds.2.trans_le (min_le_right _ _)
  obtain ⟨T, δ, hT, hTupper, hδ, hδupper, htarget⟩ :=
    Assembly.exists_assembly_times IntervalBaseline.eigenvalue_bounds.1 hlam2 hη
  obtain ⟨W, hvalue⟩ := Wing.analytic_finite_base hT hTupper hδ hδupper
    (show 0 < η / 3 by positivity)
  have hT0 : 0 < T := by linarith
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (W.eventual_barrel_witness hT0)
  refine ⟨W.dimension + p₀, ?_⟩
  intro d hd
  have hdim := Assembly.remaining_dimension hd
  rw [← hdim.2]
  obtain ⟨K, μ, u, hK, hu, hcont, hratio⟩ := hp₀ (d - W.dimension) hdim.1
  exact ⟨K, μ, u, hK, hu, hcont, by linarith⟩

end HotSpots
