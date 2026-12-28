import HotSpots.Regularity.Elliptic.BoundaryTangentSource
import HotSpots.Regularity.Elliptic.BoundaryFluxDifferentiation

/-! The actual tangential derivative solves the full-test equation with
unchanged principal coefficient and data partial_a f and
partial_a G - (partial_a A) Du. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles
variable {n : ℕ} {r R : ℝ} {A : Coefficients n R}

def Solution.tangentFlux (z : Solution A) (H : Fin (n + 1) → Space (n + 1) → Space (n + 1))
    (a : Fin (n + 1)) (x : Space (n + 1)) : Space (n + 1) :=
  A.matrix x (H a x) - z.tangentSource a x

theorem Solution.tangentPrincipal_memLp (z : Solution A)
    {H : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hH : ∀ j, HasH1Gradient (halfBox n R) (z.component j) (H j)) (a : Fin (n + 1)) :
    MemLp (fun x => A.matrix x (H a x)) 2 (volume.restrict (halfBox n R)) := by
  apply L2Raw.operator_memLp (A.regular.continuousOn.aestronglyMeasurable (halfBox_open n R).measurableSet) (hH a).2.1
  filter_upwards [ae_restrict_mem (halfBox_open n R).measurableSet] with x hx
  exact A.bounded x hx

theorem Solution.tangentFlux_coordinate (z : Solution A)
    {H : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hH : ∀ j, HasH1Gradient (halfBox n R) (z.component j) (H j)) (a i : Fin (n + 1)) :
    (fun x => inner ℝ (EuclideanSpace.single i 1) (z.tangentFlux H a x)) =ᵐ[volume.restrict (halfBox n R)]
      (fun x => inner ℝ (z.fluxGradient H i x) (EuclideanSpace.single a 1)) := by
  filter_upwards [z.vectorPartial_gradient hH a, ae_restrict_mem (halfBox_open n R).measurableSet] with x he hx
  rw [z.fluxGradient_direction H i hx, he]
  simp only [Solution.tangentFlux, Solution.tangentSource, Pi.sub_apply, inner_sub_right,
    vectorPartial_coordinate, Solution.tangentCorrection]
  ring

theorem Solution.tangent_equation (z : Solution A)
    {H : Fin (n + 1) → Space (n + 1) → Space (n + 1)} {Df : Space (n + 1) → Space (n + 1)}
    (hH : ∀ j, HasH1Gradient (halfBox n R) (z.component j) (H j))
    (hf : HasH1Gradient (halfBox n R) z.f Df) (hr : 0 < r) (hrR : r < R)
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    WeakEquation r A.matrix (H a) (fun x => inner ℝ (Df x) (EuclideanSpace.single a 1)) (z.tangentSource a) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR.le) (fun _ => hrR.le)
  have hm := (z.tangentPrincipal_memLp hH a).sub (z.tangentSource_memLp a)
  have hfe := z.full_flux_equation.tangent z.flux_memLp
    (z.fluxGradient_weak (hr.trans hrR) hH) hf hr hrR
    (hm.mono_measure (Measure.restrict_mono_set volume hsub)) a ha
    (fun i => ae_restrict_of_ae_restrict_of_subset hsub (z.tangentFlux_coordinate hH a i))
  intro φ Dφ hφ hs
  have he := hfe φ Dφ hφ hs
  have hi₁ := L2Raw.integrable_inner
    ((z.tangentPrincipal_memLp hH a).mono_measure (Measure.restrict_mono_set volume hsub)) hφ.2.1
  have hi₂ := L2Raw.integrable_inner
    ((z.tangentSource_memLp a).mono_measure (Measure.restrict_mono_set volume hsub)) hφ.2.1
  change (∫ x in halfBox n r, inner ℝ (z.tangentFlux H a x) (Dφ x)) = _ at he
  simp only [Solution.tangentFlux, inner_sub_left] at he
  rw [integral_sub hi₁ hi₂] at he
  linarith

end HotSpots.BoundaryPDE
