import HotSpots.Regularity.DifferenceQuotients.GraphShear
import HotSpots.Regularity.DifferenceQuotients.WeakVolumePullback

/-! Exact derivatives of the triangular map in the original coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.GraphShear
variable {n : ℕ}

def initial (n : ℕ) : Space (n + 1) →L[ℝ] Space n :=
  (ContinuousLinearMap.snd ℝ ℝ (Space n)).comp (LastCoordinates.coordinate n).toContinuousLinearMap

theorem initial_apply (x : Space (n + 1)) (i : Fin n) : initial n x i = x i.castSucc :=
  LastCoordinates.coordinate_init n x i

theorem initial_last : initial n (EuclideanSpace.single (Fin.last n) 1) = 0 := by
  ext i
  simp [initial_apply, Fin.castSucc_ne_last, PiLp.zero_apply]

theorem initial_tangent (i : Fin n) : initial n (EuclideanSpace.single i.castSucc 1) =
    EuclideanSpace.single i 1 := by
  ext j
  simp [initial_apply]

theorem map_eq_add (γ : Space n → ℝ) (x : Space (n + 1)) :
    map γ x = x + γ (initial n x) • EuclideanSpace.single (Fin.last n) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [map_last, PiLp.add_apply, PiLp.smul_apply, initial]
  · simp [map_init, PiLp.add_apply, PiLp.smul_apply, Fin.castSucc_ne_last]

theorem fderiv_apply {γ : Space n → ℝ} (hγ : Differentiable ℝ γ) (x v : Space (n + 1)) :
    fderiv ℝ (map γ) x v = v + (fderiv ℝ γ (initial n x) (initial n v)) •
      EuclideanSpace.single (Fin.last n) 1 := by
  have he : map γ = (fun y => y + γ (initial n y) • EuclideanSpace.single (Fin.last n) 1) :=
    funext (map_eq_add γ)
  have hh := ((hγ (initial n x)).hasFDerivAt.comp x (initial n).hasFDerivAt).smul_const
    (EuclideanSpace.single (Fin.last n) 1 : Space (n + 1))
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).add hh).fderiv
  change fderiv ℝ (fun y => y + γ (initial n y) • EuclideanSpace.single (Fin.last n) 1) x = _ at hd
  rw [he, hd]
  rfl

theorem fderiv_normal {γ : Space n → ℝ} (hγ : Differentiable ℝ γ) (x : Space (n + 1)) :
    fderiv ℝ (map γ) x (EuclideanSpace.single (Fin.last n) 1) =
      EuclideanSpace.single (Fin.last n) 1 := by
  rw [fderiv_apply hγ, initial_last, map_zero, zero_smul, add_zero]

theorem fderiv_tangent {γ : Space n → ℝ} (hγ : Differentiable ℝ γ) (x : Space (n + 1)) (a : Fin n) :
    fderiv ℝ (map γ) x (EuclideanSpace.single a.castSucc 1) =
      EuclideanSpace.single a.castSucc 1 +
        (fderiv ℝ γ (initial n x) (EuclideanSpace.single a 1)) • EuclideanSpace.single (Fin.last n) 1 := by
  rw [fderiv_apply hγ, initial_tangent]

theorem field_normal {γ : Space n → ℝ} (hγ : Differentiable ℝ γ) (x G : Space (n + 1)) :
    inner ℝ (VolumePullback.field (map γ) x G) (EuclideanSpace.single (Fin.last n) 1) =
      inner ℝ G (EuclideanSpace.single (Fin.last n) 1) := by
  rw [VolumePullback.field, ContinuousLinearMap.adjoint_inner_left, fderiv_normal hγ]

theorem field_tangent {γ : Space n → ℝ} (hγ : Differentiable ℝ γ) (x G : Space (n + 1)) (a : Fin n) :
    inner ℝ (VolumePullback.field (map γ) x G) (EuclideanSpace.single a.castSucc 1) =
      inner ℝ G (EuclideanSpace.single a.castSucc 1) +
        fderiv ℝ γ (initial n x) (EuclideanSpace.single a 1) *
          inner ℝ G (EuclideanSpace.single (Fin.last n) 1) := by
  rw [VolumePullback.field, ContinuousLinearMap.adjoint_inner_left, fderiv_tangent hγ,
    inner_add_right, real_inner_smul_right]

end HotSpots.GraphShear
