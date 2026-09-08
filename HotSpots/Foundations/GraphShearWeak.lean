import HotSpots.Foundations.GraphShearDerivative
import HotSpots.Foundations.BoundedVolumePullback
import HotSpots.Foundations.CoordinateWeakGradient

/-! The actual triangular weak chain rule, in the original coordinate
directions and with no distance-to-boundary restriction on the domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.GraphShear
variable {n : ℕ} {O : Set (Space (n + 1))} {γ : Space n → ℝ}

theorem weak (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient O f G) :
    HasH1Gradient (map γ ⁻¹' O) (fun x => f (map γ x))
      (fun x => VolumePullback.field (map γ) x (G (map γ x))) :=
  VolumePullback.weak_bounded (homeomorph hγ.continuous) (contDiff hγ)
    (preserving hγ.continuous) ho hb hf

theorem weak_normal (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient O f G) :
    HasWeakPartial (map γ ⁻¹' O) (EuclideanSpace.single (Fin.last n) 1)
      (fun x => f (map γ x))
      (fun x => inner ℝ (G (map γ x)) (EuclideanSpace.single (Fin.last n) 1)) := by
  apply ((weak hγ ho hb hf).weakPartial (EuclideanSpace.single (Fin.last n) 1)).congr EventuallyEq.rfl
  exact Eventually.of_forall fun x => field_normal (hγ.differentiable (by simp)) x (G (map γ x))

def coefficient (γ : Space n → ℝ) (a : Fin n) (x : Space (n + 1)) : ℝ :=
  fderiv ℝ γ (initial n x) (EuclideanSpace.single a 1)

theorem coefficient_smooth (hγ : ContDiff ℝ ∞ γ) (a : Fin n) : ContDiff ℝ ∞ (coefficient γ a) := by
  exact ((hγ.fderiv_right (by simp)).comp (initial n).contDiff).clm_apply contDiff_const

theorem weak_tangent (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)} (hf : HasH1Gradient O f G)
    (a : Fin n) :
    HasWeakPartial (map γ ⁻¹' O) (EuclideanSpace.single a.castSucc 1)
      (fun x => f (map γ x))
      (fun x => inner ℝ (G (map γ x)) (EuclideanSpace.single a.castSucc 1) +
        coefficient γ a x * inner ℝ (G (map γ x)) (EuclideanSpace.single (Fin.last n) 1)) := by
  apply ((weak hγ ho hb hf).weakPartial (EuclideanSpace.single a.castSucc 1)).congr EventuallyEq.rfl
  exact Eventually.of_forall fun x => field_tangent (hγ.differentiable (by simp)) x (G (map γ x)) a

end HotSpots.GraphShear
