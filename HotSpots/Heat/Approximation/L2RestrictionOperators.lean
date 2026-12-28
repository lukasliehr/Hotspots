import HotSpots.Heat.Approximation.L2RestrictedMeasure

/-! Restriction and scalar zero extension as bounded linear operators. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Restriction

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ ν : Measure α} {S : Set α} (hS : MeasurableSet S) (hν : ν = μ.restrict S)

theorem restrict_inner_extend (f : Lp E 2 μ) (g : Lp E 2 ν) :
    inner ℝ (restrict hν f) g = inner ℝ f (extend hS hν g) := by
  calc
    _ = inner ℝ g (restrict hν f) := real_inner_comm _ _
    _ = inner ℝ (extend hS hν g) f := (extend_inner_restrict hS hν g f).symm
    _ = _ := real_inner_comm _ _

def restrictL : Lp E 2 μ →L[ℝ] Lp E 2 ν :=
  ({ toFun := restrict hν
     map_add' := by
       intro f g
       apply ext_inner_right ℝ
       intro z
       rw [restrict_inner_extend hS hν, inner_add_left, inner_add_left,
         restrict_inner_extend hS hν, restrict_inner_extend hS hν]
     map_smul' := by
       intro c f
       apply ext_inner_right ℝ
       intro z
       rw [restrict_inner_extend hS hν, real_inner_smul_left, real_inner_smul_left,
         restrict_inner_extend hS hν]
       rfl } : Lp E 2 μ →ₗ[ℝ] Lp E 2 ν).mkContinuous 1 (fun f => by
         change ‖restrict hν f‖ ≤ 1 * ‖f‖
         simpa only [one_mul] using restrict_norm_le hν f)

def extendL : Lp E 2 ν →L[ℝ] Lp E 2 μ :=
  ({ toFun := extend hS hν
     map_add' := by
       intro f g
       apply ext_inner_right ℝ
       intro z
       rw [extend_inner_restrict hS hν, inner_add_left, inner_add_left,
         extend_inner_restrict hS hν, extend_inner_restrict hS hν]
     map_smul' := by
       intro c f
       apply ext_inner_right ℝ
       intro z
       rw [extend_inner_restrict hS hν, real_inner_smul_left, real_inner_smul_left,
         extend_inner_restrict hS hν]
       rfl } : Lp E 2 ν →ₗ[ℝ] Lp E 2 μ).mkContinuous 1 (fun f => by
         change ‖extend hS hν f‖ ≤ 1 * ‖f‖
         rw [extend_norm, one_mul])

theorem restrictL_apply (f : Lp E 2 μ) : restrictL hS hν f = restrict hν f := rfl

theorem extendL_apply (f : Lp E 2 ν) : extendL hS hν f = extend hS hν f := rfl

theorem restrict_extend (f : Lp E 2 ν) : restrict hν (extend hS hν f) = f := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le (hν ▸ Measure.restrict_le_self)
  have hmem : ∀ᵐ x ∂ν, x ∈ S := hν ▸ ae_restrict_mem hS
  apply Lp.ext
  filter_upwards [restrict_ae hν (extend hS hν f), hac.ae_eq (extend_ae hS hν f), hmem] with x hr he hx
  rw [hr, he, indicator_of_mem hx]

theorem restrictL_extendL : (restrictL (E := E) hS hν).comp (extendL hS hν) = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro f
  exact restrict_extend hS hν f

theorem restrictL_opNorm : ‖restrictL (E := E) hS hν‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul, restrictL_apply] using restrict_norm_le hν f

theorem extendL_opNorm : ‖extendL (E := E) hS hν‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul, extendL_apply, extend_norm] using le_refl ‖f‖

end HotSpots.L2Restriction
