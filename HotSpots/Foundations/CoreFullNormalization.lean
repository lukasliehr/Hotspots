import HotSpots.Foundations.CoreFullRestriction
import HotSpots.Foundations.CoreHalfMaximum

/-! The fixed full-core representative yields the very same normalized actual half core. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev

theorem full_core_normalization {D b : ℝ} (hD : 0 < D) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n)
    (u : graph (CoreParity.probability hD hψ hb β hn))
    (hu : IsFormEigenfunction (CoreParity.probability hD hψ hb β hn)
      (CoreMixed.coreValue hD.le hψ hb β n) u)
    (hodd : weightedGraphReflection (CoreParity.probability hD hψ hb β hn)
      (CoreParity.probability_symmetry hD hψ hb β hn) u = -u)
    (hpos : ∀ᵐ z ∂volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
      0 < scalarMap (CoreParity.probability hD hψ hb β hn) u z)
    {f : Space (n + 1) → ℝ} (hcont : ContinuousOn f (closure (CorePotential.core n)))
    (hrep : scalarMap (CoreParity.probability hD hψ hb β hn) u =ᵐ[
      (CoreParity.probability hD hψ hb β hn).measure] f)
    (hM : 0 < maxOn (closure (CorePotential.core n)) (fun x => |f x|)) :
    let M := maxOn (closure (CorePotential.core n)) (fun x => |f x|)
    ∃ v : NormalizedCore hD.le hψ hb β hn,
      v.value = (fun x => f x / M) ∧
      (∀ x ∈ closure (CorePotential.core n), f (reflection n x) / M = -(f x / M)) := by
  let U := CoreParity.probability hD hψ hb β hn
  let W := coreWeight hD.le hψ hb β n
  let H := closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))
  let C := closure (CorePotential.core n)
  let M := maxOn C (fun x => |f x|)
  have hsub0 : domain 4 (ball (0 : Space n) (2 * Real.sqrt n)) ⊆ CorePotential.core n :=
    slab_mono (a := 0) (b := 4) (c := -4) (e := 4) (by norm_num) le_rfl
  have hsub : H ⊆ C := closure_mono hsub0
  have hrepH := (U.ae_iff.mp hrep).filter_mono (ae_mono (Measure.restrict_mono hsub0 le_rfl))
  have hnonneg : ∀ z ∈ H, 0 ≤ f z :=
    StatementAudit.closure_nonneg_of_ae (domain_open isOpen_ball) (hcont.mono hsub) (by
      filter_upwards [hrepH, hpos] with z hz hp
      rw [← hz]
      exact hp.le)
  have hoddA : (fun z => scalarMap U u (reflection n z)) =ᵐ[U.measure]
      (fun z => -scalarMap U u z) := by
    have hr := weightedGraphReflection_scalar U (CoreParity.probability_symmetry hD hψ hb β hn) u
    rw [hodd, map_neg] at hr
    exact hr.symm.trans (Lp.coeFn_neg (scalarMap U u))
  have hoddF : ∀ z ∈ C, f (reflection n z) = -f z :=
    continuous_odd_on_closure isOpen_ball hcont (U.ae_iff.mp hrep) (U.ae_iff.mp hoddA)
  have hmax : maxOn H f = M := (full_abs_max_eq_half_max hn hcont hoddF hnonneg).symm
  obtain ⟨v, hweak, hvrep⟩ := full_core_restriction hD hψ hb β hn u hu hodd
  let vn : coreSpace hD.le hψ hb β hn := M⁻¹ • v
  have hfc : ContinuousOn (fun x => f x / M) H := (hcont.mono hsub).div_const M
  have hnr : scalarMap W vn.val =ᵐ[W.measure] (fun x => f x / M) := by
    change scalarMap W (M⁻¹ • v.val) =ᵐ[W.measure] (fun x => f x / M)
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul M⁻¹ (scalarMap W v.val), W.ae_iff.mpr (hvrep.trans hrepH)] with x hx hr
    rw [hx]
    change M⁻¹ * scalarMap W v.val x = f x / M
    rw [hr]
    ring
  have hnmax : maxOn H (fun x => f x / M) = 1 := by
    have hhc : IsCompact H := (domain_bounded isBounded_ball).isCompact_closure
    have hhn : H.Nonempty := (domain_nonempty IntervalBaseline.length_pos
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))).mono subset_closure
    have hlu := StatementAudit.maxOn_isLUB hhc hhn (hcont.mono hsub)
    have hln := StatementAudit.maxOn_isLUB hhc hhn hfc
    apply le_antisymm
    · apply hln.2
      rintro _ ⟨x, hx, rfl⟩
      apply (div_le_one hM).mpr
      exact (hlu.1 ⟨x, hx, rfl⟩).trans_eq hmax
    · obtain ⟨x, hx, he⟩ := StatementAudit.maxOn_attained hhc hhn (hcont.mono hsub)
      have heM : f x = M := he.trans hmax
      have hb := hln.1 ⟨x, hx, rfl⟩
      simpa only [heM, div_self (show M ≠ 0 from hM.ne')] using hb
  have hnweak : ∀ w : coreSpace hD.le hψ hb β hn,
      energy W vn.val w.val = CoreMixed.coreValue hD.le hψ hb β n *
        inner ℝ (scalarMap W vn.val) (scalarMap W w.val) := by
    intro w
    change energy W (M⁻¹ • v.val) w.val = _
    have he : energy W (M⁻¹ • v.val) w.val = M⁻¹ * energy W v.val w.val := by
      simp only [energy, map_smul, real_inner_smul_left]
    rw [he, hweak]
    change _ = CoreMixed.coreValue hD.le hψ hb β n * inner ℝ (scalarMap W (M⁻¹ • v.val)) (scalarMap W w.val)
    rw [map_smul, real_inner_smul_left]
    ring
  refine ⟨⟨vn, fun x => f x / M, hnweak, hfc, hnr, hnmax⟩, rfl, ?_⟩
  intro x hx
  rw [hoddF x hx, neg_div]

end HotSpots.CoreCold
