import HotSpots.Wings.SpectralLimit.WingEigenCluster
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Actual wing eigenvalues converge through all real stiffness tails; every unit eigenfamily has a signed core limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n)) [IsProbabilityMeasure V.measure]
  {a : ℝ} (ha : 0 < a)
  (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
  (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
  (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
  (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ ell : ℝ in atTop, firstValue hc hm hM hn hE ell < coreFirst V hn + ε)

include ha hscale hEV he hP hupper

theorem firstValue_tendsto_core :
    Tendsto (firstValue hc hm hM hn hE) atTop (𝓝 (coreFirst V hn)) := by
  apply tendsto_of_subseq_tendsto
  intro e heℓ
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun j => firstValue hc hm hM hn hE (e j)) :=
    ⟨coreFirst V hn + 1, (heℓ.eventually (hupper 1 (by norm_num))).mono (fun _ hj => hj.le)⟩
  obtain ⟨M, hMb⟩ := hb.bddAbove_range
  obtain ⟨L, _, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq
    (fun j => (show firstValue hc hm hM hn hE (e j) ∈ Icc (0 : ℝ) M from
      ⟨(firstValue_pos hc hm hM hn hE (e j)).le, hMb (mem_range_self j)⟩))
  have heφ := heℓ.comp hφ.tendsto_atTop
  choose F hF hunit using (fun j => probability_unit_first_exists hc hm hM hn hE (e (φ j)))
  obtain ⟨_, _, _, _, _, _, _, hlo⟩ := eigenvalue_cluster_core hc hm hM hn hE V ha hscale hEV he hP
    (fun j => e (φ j)) heφ F hF hunit hL
  have hhi : L ≤ coreFirst V hn := by
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto hL ((heφ.eventually (hupper ε hε)).mono (fun _ hj => hj.le))
  have hEq := le_antisymm hhi hlo
  change Tendsto (fun j => firstValue hc hm hM hn hE (e (φ j))) atTop (𝓝 L) at hL
  exact ⟨φ, by simpa only [hEq] using hL⟩

theorem signed_core_limit (u : graph V) (hu : IsFormEigenfunction V (coreFirst V hn) u)
    (hnu : ‖scalarMap V u‖ = 1)
    (hsimple : Module.finrank ℝ (Variational.formEigenspace (scalarMap V) (coreFirst V hn)) = 1)
    (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hF : ∀ j, IsFormEigenfunction (weight hc hm hM hn hE (e j)) (firstValue hc hm hM hn hE (e j)) (F j))
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V u)) ∨
       Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (-scalarMap V u))) :=
  eigenvalue_cluster_signed hc hm hM hn hE V ha hscale hEV he hP e heℓ F hF hunit
    ((firstValue_tendsto_core hc hm hM hn hE V ha hscale hEV he hP hupper).comp heℓ) u hu hnu hsimple

end HotSpots.Wing
