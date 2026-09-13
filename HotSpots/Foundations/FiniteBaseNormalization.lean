import HotSpots.Foundations.FiniteWeightedBase
import HotSpots.Foundations.WeightedEigenNormalization

/-! The finite base has a continuous first eigenfunction with both exact maximum normalizations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.FiniteWeightedBase
open WeightedSobolev
variable {T r : ℝ} (W : FiniteWeightedBase T r)

def maximum : ℝ := maxOn (closure W.domain) (fun x => |W.phi x|)
def normalized : Space W.dimension → ℝ := fun x => W.phi x / W.maximum

theorem normalized_continuous : ContinuousOn W.normalized (closure W.domain) := W.continuous.div_const _

theorem normalized_eigen : Weighted.IsEigenfunction W.base.weight W.base.value W.normalized := by
  let u := W.maximum⁻¹ • W.u
  have hu : IsFormEigenfunction W.base.weight W.base.value u :=
    form_eigen_smul W.base.weight W.eigen (inv_ne_zero W.maximum_pos.ne')
  apply (isEigenfunction_iff W.base.weight).mpr
  refine ⟨u, hu, ?_⟩
  change scalarMap W.base.weight (W.maximum⁻¹ • W.u) =ᵐ[W.base.weight.measure] W.normalized
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul W.maximum⁻¹ (scalarMap W.base.weight W.u), W.represents] with x hx hr
  rw [hx]
  change W.maximum⁻¹ * scalarMap W.base.weight W.u x = W.phi x / W.maximum
  rw [hr]
  ring

theorem normalized_abs_le_one {x : Space W.dimension} (hx : x ∈ closure W.domain) :
    |W.normalized x| ≤ 1 := by
  change |W.phi x / W.maximum| ≤ 1
  rw [abs_div, abs_of_pos (show 0 < W.maximum from W.maximum_pos)]
  apply (div_le_one W.maximum_pos).mpr
  exact (StatementAudit.maxOn_isLUB W.base.domain.2.2.1.isCompact_closure
    (W.base.domain.1.mono subset_closure) W.continuous.abs).1 ⟨x, hx, rfl⟩

theorem normalized_maximum : maxOn (closure W.domain) W.normalized = 1 := W.signed_maximum

theorem normalized_abs_maximum : maxOn (closure W.domain) (fun x => |W.normalized x|) = 1 := by
  have hcomp := W.base.domain.2.2.1.isCompact_closure
  have hn := W.base.domain.1.mono subset_closure
  have hlu := StatementAudit.maxOn_isLUB hcomp hn W.normalized_continuous.abs
  apply le_antisymm
  · apply hlu.2
    rintro _ ⟨x, hx, rfl⟩
    exact W.normalized_abs_le_one hx
  · obtain ⟨x, hx, he⟩ := StatementAudit.maxOn_attained hcomp hn W.normalized_continuous
    rw [W.normalized_maximum] at he
    have hh := hlu.1 ⟨x, hx, rfl⟩
    simpa only [he, abs_one] using hh

end HotSpots.FiniteWeightedBase
