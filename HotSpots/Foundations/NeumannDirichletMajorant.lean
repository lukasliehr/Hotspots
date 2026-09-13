import HotSpots.Foundations.DirichletSubcriticalComparison
import HotSpots.Foundations.RatioBasics
import HotSpots.Foundations.ClosureOrderBounds

/-! Comparison of the exact original continuous Neumann witness with the
constructed boundary-one solution, including its signed ratio consequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (hd2 : 2 ≤ d)
  (hD : IsBoundedConvexDomain D) {μ : ℝ} {ψ : Space d → ℝ}
  (hψ : IsFirstNeumannEigenfunction D μ ψ)

include hψ

theorem source_first_dirichlet_gap :
    μ < value (OrdinaryNeumann.weight D) (by omega) hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 0 := by
  rw [OrdinaryNeumann.first_value_eq (by omega) hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hψ]
  exact first_neumann_lt_dirichlet hd2 hD.2.1 hD.2.2.1 hD.2.2.2 hD.1

variable [IsFiniteMeasure (volume.restrict D)] (hcont : ContinuousOn ψ (closure D))

include hcont

theorem source_subcritical_majorant :
    ∀ᵐ x ∂volume.restrict D, ψ x / maxOn (frontier D) ψ ≤
      scalarMap (OrdinaryNeumann.weight D)
        (solution (OrdinaryNeumann.weight D) (by omega) hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
          μ hψ.1.le (source_first_dirichlet_gap hd2 hD hψ)) x := by
  let W := OrdinaryNeumann.weight D
  have hB : 0 < maxOn (frontier D) ψ := first_frontier_max_pos (by omega) hD hψ hcont
  obtain ⟨u, hu, hrep⟩ := (isEigenfunction_iff W).mp (OrdinaryNeumann.eigen_iff.mpr hψ.2.1)
  let f : graph W := (maxOn (frontier D) ψ)⁻¹ • u
  have hf : IsFormEigenfunction W μ f := form_eigen_smul W hu (inv_ne_zero hB.ne')
  have hfrep : scalarMap W f =ᵐ[W.measure] (fun x => ψ x / maxOn (frontier D) ψ) := by
    change scalarMap W ((maxOn (frontier D) ψ)⁻¹ • u) =ᵐ[W.measure] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (maxOn (frontier D) ψ)⁻¹ (scalarMap W u), hrep] with x hx he
    rw [hx, Pi.smul_apply, smul_eq_mul, he, div_eq_mul_inv, mul_comm]
  have hcomparison := continuous_subcritical_comparison W (by omega) hD.2.1 hD.2.2.1
    hD.2.2.2 hD.1 μ hψ.1.le (source_first_dirichlet_gap hd2 hD hψ) f
    (fun v => by simpa only [variational_energy] using hf.2 v.val)
    (hcont.div_const _) hfrep (fun x hx => by
      apply (div_le_one hB).mpr
      exact le_csSup ((StatementAudit.frontier_compact hD).image_of_continuousOn
        (hcont.mono frontier_subset_closure)).bddAbove ⟨x, hx, rfl⟩)
  apply W.ae_iff.mp
  filter_upwards [hcomparison, hfrep] with x hx he
  rwa [← he]

theorem source_ratio_le_of_subcritical_bound {M : ℝ}
    (hM : ∀ᵐ x ∂volume.restrict D,
      scalarMap (OrdinaryNeumann.weight D)
        (solution (OrdinaryNeumann.weight D) (by omega) hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
          μ hψ.1.le (source_first_dirichlet_gap hd2 hD hψ)) x ≤ M) : HS D ψ ≤ M := by
  have hae : ∀ᵐ x ∂volume.restrict D, ψ x / maxOn (frontier D) ψ ≤ M := by
    filter_upwards [source_subcritical_majorant hd2 hD hψ hcont, hM] with x hx hm
    exact hx.trans hm
  have hclosure := StatementAudit.closure_le_of_ae hD.2.1
    (hcont.div_const (maxOn (frontier D) ψ)) continuousOn_const hae
  obtain ⟨x, hx, he⟩ := StatementAudit.closure_max_attained hD hcont
  simpa only [HS, he] using hclosure x hx

end HotSpots.Dirichlet
