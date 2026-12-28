import HotSpots.Regularity.Extension.SmoothWeakArray
import HotSpots.Regularity.Extension.AxialScaling

/-! Concrete finite sums and axial pullbacks of compact smooth tests. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.SmoothWeakArray
variable {d n : ℕ}

def weightedSum {ι : Type*} [Fintype ι] (c : ι → ℝ) (φ : ι → Test d) : Test d where
  toFun x := ∑ i, c i * φ i x
  smooth := ContDiff.sum fun i _ => contDiff_const.mul (φ i).smooth
  compact := by
    classical
    have aux : ∀ s : Finset ι, HasCompactSupport (fun x => ∑ i ∈ s, c i * φ i x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using! (HasCompactSupport.zero : HasCompactSupport (fun _ : Space d => (0 : ℝ)))
      | @insert i s hi ih => simpa only [Finset.sum_insert hi] using! (φ i).compact.mul_left.add ih
    exact aux Finset.univ
  supported := subset_univ _

theorem weightedSum_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (φ : ι → Test d) (x : Space d) :
    weightedSum c φ x = ∑ i, c i * φ i x := rfl

theorem weightedSum_fderiv {ι : Type*} [Fintype ι] (c : ι → ℝ) (φ : ι → Test d)
    (x v : Space d) : fderiv ℝ (weightedSum c φ) x v = ∑ i, c i * fderiv ℝ (φ i) x v := by
  change fderiv ℝ (fun x => ∑ i, c i * φ i x) x v = _
  rw [fderiv_fun_sum (fun i _ => ((φ i).smooth.differentiable (by simp)).differentiableAt.const_mul (c i))]
  simp only [ContinuousLinearMap.sum_apply, fderiv_const_mul ((φ _).smooth.differentiable (by simp)).differentiableAt,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

def axial (t : ℝ) (ht : t ≠ 0) (φ : Test (n + 1)) : Test (n + 1) where
  toFun x := φ (AxialScaling.linear n t x)
  smooth := φ.smooth.comp (AxialScaling.linear n t).contDiff
  compact := φ.compact.comp_homeomorph (AxialScaling.equiv n t ht).toHomeomorph
  supported := subset_univ _

theorem axial_apply (t : ℝ) (ht : t ≠ 0) (φ : Test (n + 1)) (x : Space (n + 1)) :
    axial t ht φ x = φ (AxialScaling.linear n t x) := rfl

theorem axial_fderiv (t : ℝ) (ht : t ≠ 0) (φ : Test (n + 1)) (i : Fin (n + 1))
    (x : Space (n + 1)) :
    fderiv ℝ (axial t ht φ) x (EuclideanSpace.single i 1) =
      (if i = 0 then t else 1) * fderiv ℝ φ (AxialScaling.linear n t x) (EuclideanSpace.single i 1) := by
  change fderiv ℝ (φ ∘ AxialScaling.linear n t) x _ = _
  rw [fderiv_comp x ((φ.smooth.differentiable (by simp)).differentiableAt)
    (AxialScaling.linear n t).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, AxialScaling.linear_single,
    map_smul, smul_eq_mul]

end HotSpots.SmoothWeakArray
