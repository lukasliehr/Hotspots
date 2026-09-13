import HotSpots.Foundations.DirichletNeumannComparison
import HotSpots.Foundations.PositiveGraphEnergy
import HotSpots.Foundations.OrdinaryFirstSpectrum
import HotSpots.Foundations.ContinuousZeroDirichlet
import HotSpots.Foundations.WeightedEigenfunctionIdentities
import HotSpots.Foundations.WeightedEigenNormalization

/-! Strict frontier signs for every continuous representative of an actual
first Neumann state, with no simplicity or boundary regularity hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}
variable (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

theorem subcritical_eigen_frontier_pos {μ : ℝ} {u : graph (OrdinaryNeumann.weight D)}
    (hμ : 0 < μ) (hu : IsFormEigenfunction (OrdinaryNeumann.weight D) μ u)
    (hμD : μ < value (OrdinaryNeumann.weight D) hd ho hb hc hn 0)
    {f : Space d → ℝ} (hf : ContinuousOn f (closure D))
    (hrep : scalarMap (OrdinaryNeumann.weight D) u =ᵐ[(OrdinaryNeumann.weight D).measure] f) :
    ∃ x ∈ frontier D, 0 < f x := by
  let W := OrdinaryNeumann.weight D
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hweighted : Weighted.IsEigenfunction W μ (scalarMap W u) :=
    (isEigenfunction_iff W).mpr ⟨u, hu, .rfl⟩
  have hm := hweighted.integral_eq_zero hμ.ne'
  let p := positivePart W ho hb hc hn u
  have hpn : scalarMap W p ≠ 0 := positivePart_scalar_ne_zero W ho hb hc hn hu.1 hm
  by_contra! hno
  have hpcont : ContinuousOn (fun x => max (f x) 0) (closure D) :=
    continuous_max.comp_continuousOn (hf.prodMk continuousOn_const)
  have hprep : scalarMap W p =ᵐ[W.measure] (fun x => max (f x) 0) := by
    filter_upwards [positivePart_scalar W ho hb hc hn u, hrep] with x hp hx
    rw [hp, hx]
  have hpS : p ∈ space W := continuous_zero_boundary_mem_of_bounded W ho hb hc hn hpcont hprep
    (fun x hx => max_eq_right (hno x hx))
  have hbound := ground_lower_bound W hd ho hb hc hn (⟨p, hpS⟩ : space W)
  have he := positivePart_eigen_energy W ho hb hc hn hu
  have hnorm : 0 < ‖scalarMap W p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpn)
  change value W hd ho hb hc hn 0 * ‖scalarMap W p‖ ^ 2 ≤ energy W p p at hbound
  change energy W p p = μ * ‖scalarMap W p‖ ^ 2 at he
  nlinarith

include ho hb hc hn

omit hd in
theorem first_frontier_pos_neg (hd2 : 2 ≤ d) {μ : ℝ} {f : Space d → ℝ}
    (hf : IsFirstNeumannEigenfunction D μ f) (hcont : ContinuousOn f (closure D)) :
    (∃ x ∈ frontier D, 0 < f x) ∧ (∃ x ∈ frontier D, f x < 0) := by
  have hd : 0 < d := by omega
  let W := OrdinaryNeumann.weight D
  have hμD : μ < value W hd ho hb hc hn 0 := by
    rw [OrdinaryNeumann.first_value_eq hd ho hb hc hn hf]
    exact first_neumann_lt_dirichlet hd2 ho hb hc hn
  obtain ⟨u, hu, hrep⟩ := (isEigenfunction_iff W).mp (OrdinaryNeumann.eigen_iff.mpr hf.2.1)
  refine ⟨subcritical_eigen_frontier_pos hd ho hb hc hn hf.1 hu hμD hcont hrep, ?_⟩
  have hneg : IsFormEigenfunction W μ (-u) := by
    simpa only [neg_one_smul] using form_eigen_smul W hu (by norm_num : (-1 : ℝ) ≠ 0)
  have hnegrep : scalarMap W (-u) =ᵐ[W.measure] (fun x => -f x) := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (scalarMap W u), hrep] with x hx he
    rw [hx]
    change -scalarMap W u x = -f x
    rw [he]
  obtain ⟨x, hx, hv⟩ := subcritical_eigen_frontier_pos hd ho hb hc hn hf.1 hneg hμD hcont.neg hnegrep
  exact ⟨x, hx, neg_pos.mp hv⟩

omit hd in
theorem first_frontier_extrema (hd2 : 2 ≤ d) {μ : ℝ} {f : Space d → ℝ}
    (hf : IsFirstNeumannEigenfunction D μ f) (hcont : ContinuousOn f (closure D)) :
    0 < maxOn (frontier D) f ∧ sInf (f '' frontier D) < 0 ∧
      maxOn (frontier D) f ≤ maxOn (closure D) f := by
  obtain ⟨⟨x, hx, hxp⟩, ⟨y, hy, hyn⟩⟩ := first_frontier_pos_neg ho hb hc hn hd2 hf hcont
  have hF : IsCompact (frontier D) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hFI := hF.image_of_continuousOn (hcont.mono frontier_subset_closure)
  have hCI := hb.isCompact_closure.image_of_continuousOn hcont
  refine ⟨hxp.trans_le (le_csSup hFI.bddAbove ⟨x, hx, rfl⟩),
    (csInf_le hFI.bddBelow ⟨y, hy, rfl⟩).trans_lt hyn, ?_⟩
  exact csSup_le ⟨f x, x, hx, rfl⟩ (by
    rintro z ⟨a, ha, rfl⟩
    exact le_csSup hCI.bddAbove ⟨a, frontier_subset_closure ha, rfl⟩)

end HotSpots.Dirichlet
