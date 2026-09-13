import HotSpots.Foundations.CylinderMixedNormalizedGround
import HotSpots.Foundations.CylinderMixedHeatEigen

/-! Positivity follows from maximum-one normalization of the actual ground state. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem weak_eigen_of_max_one {ev : ℝ} (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W v.val))
    {f : Space (n + 1) → ℝ} (hf : ContinuousOn f (closure (domain A B)))
    (he : scalarMap W u.val =ᵐ[W.measure] f)
    (hm : maxOn (closure (domain A B)) f = 1) :
    Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn W) ev u := by
  refine ⟨?_, fun v => (mixed_variational_energy hA ho hb hc hn W u v).trans (hu v)⟩
  intro hz
  have hz' : scalarMap W u.val = 0 := hz
  have hzero : f =ᵐ[volume.restrict (domain A B)] (fun _ => 0) := W.ae_iff.mp (by
    filter_upwards [he, Lp.coeFn_zero ℝ 2 W.measure] with z hez hzz
    rw [← hez, hz', hzz]
    rfl)
  have hcl := StatementAudit.continuous_representatives_agree (domain_open ho)
    hf continuousOn_const hzero
  obtain ⟨z, hzk, hzm⟩ := StatementAudit.maxOn_attained (domain_bounded hb).isCompact_closure
    ((domain_nonempty hA hn).mono subset_closure) hf
  have hh := hcl hzk
  rw [hzm, hm] at hh
  norm_num at hh

theorem normalized_ground_bounds (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = mixedValue hA ho hb hc hn W 0 *
        inner ℝ (scalarMap W u.val) (scalarMap W v.val))
    {f : Space (n + 1) → ℝ} (hf : ContinuousOn f (closure (domain A B)))
    (he : scalarMap W u.val =ᵐ[W.measure] f)
    (hm : maxOn (closure (domain A B)) f = 1) :
    ∀ z ∈ closure (domain A B), 0 ≤ f z ∧ f z ≤ 1 := by
  have heig := weak_eigen_of_max_one hA ho hb hc hn W u hu hf he hm
  obtain ⟨g, hg, hpos, hsimple⟩ := mixed_ground_positive_simple hA ho hb hc hn W
  obtain ⟨c, hcu⟩ := hsimple u heig
  have hrep : f =ᵐ[W.measure] fun z => c * scalarMap W g.val z := by
    have hsu : scalarMap W u.val = c • scalarMap W g.val := by
      rw [hcu]
      exact map_smul (scalarMap W) c g.val
    filter_upwards [he, Lp.coeFn_smul c (scalarMap W g.val)] with z hez hcz
    rw [← hez, hsu, hcz]
    rfl
  have hcpos : 0 < c := by
    by_contra! hcle
    have hcl : ∀ z ∈ closure (domain A B), f z ≤ 0 :=
      StatementAudit.closure_le_of_ae (domain_open ho) hf continuousOn_const (W.ae_iff.mp (by
        filter_upwards [hrep, hpos] with z hz hzp
        rw [hz]
        exact mul_nonpos_of_nonpos_of_nonneg hcle hzp.le))
    obtain ⟨z, hzk, hzm⟩ := StatementAudit.maxOn_attained (domain_bounded hb).isCompact_closure
      ((domain_nonempty hA hn).mono subset_closure) hf
    have hh := hcl z hzk
    rw [hzm, hm] at hh
    norm_num at hh
  have hnonneg := StatementAudit.closure_nonneg_of_ae (domain_open ho) hf (W.ae_iff.mp (by
    filter_upwards [hrep, hpos] with z hz hzp
    rw [hz]
    exact mul_nonneg hcpos.le hzp.le))
  intro z hz
  refine ⟨hnonneg z hz, ?_⟩
  rw [← hm]
  exact (StatementAudit.maxOn_isLUB (domain_bounded hb).isCompact_closure
    ((domain_nonempty hA hn).mono subset_closure) hf).1 ⟨z, hz, rfl⟩

end HotSpots.Cylinder
