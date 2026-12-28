import HotSpots.Regularity.Extension.FiniteDerivativeUniformCauchy
import HotSpots.Regularity.Extension.FiniteDerivativeOperator
import HotSpots.Regularity.Extension.CoordinateDifferentialLimit

/-! Uniform limits of every required coordinate derivative are actual
derivatives of a C^k limit. The proof passes the elementary derivative-limit
theorem one order at a time and assembles the finite coordinate differential. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {d : ℕ}

def iteratedPartial (f : Space d → ℝ) (w : List (Fin d)) : Space d → ℝ :=
  w.foldl (fun g i => fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) f

theorem iteratedPartial_nil (f : Space d → ℝ) : iteratedPartial f [] = f := rfl

theorem iteratedPartial_cons (f : Space d → ℝ) (i : Fin d) (w : List (Fin d)) :
    iteratedPartial f (i :: w) = iteratedPartial (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) w := rfl

theorem iteratedPartial_test (φ : SmoothWeakArray.Test d) (w : List (Fin d)) :
    iteratedPartial φ w = φ.iterateDirections w := by
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih => exact ih (φ.direction (EuclideanSpace.single i 1))

namespace SmoothWeakArray
variable {K : Set (Space d)}

theorem exists_ck_uniform_limit (hK : IsCompact K) (k : ℕ) (φ : ℕ → Test d)
    (hs : ∀ j, tsupport (φ j) ⊆ K)
    (hseq : CauchySeq (fun j => onArray univ (d + k) (φ j))) :
    ∃ F : Space d → ℝ, ContDiff ℝ k F ∧
      (∀ w : List (Fin d), w.length ≤ k →
        TendstoUniformly (fun j x => (φ j).iterateDirections w x) (iteratedPartial F w) atTop) ∧
      ∀ x ∉ K, F x = 0 := by
  induction k generalizing φ with
  | zero =>
    obtain ⟨F, hFc, hFt, hFz⟩ := exists_iterated_uniform_limit hK φ hs hseq [] (by simp)
    refine ⟨F, contDiff_zero.mpr hFc, ?_, hFz⟩
    intro w hw
    have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact hFt
  | succ k ih =>
    obtain ⟨F, hFc, hFt, hFz⟩ := exists_iterated_uniform_limit hK φ hs hseq [] (by simp)
    have hder (i : Fin d) : CauchySeq (fun j => onArray univ (d + k) ((φ j).direction (EuclideanSpace.single i 1))) := by
      have ht := (WeakArray.derivativeL (m := d + k) isOpen_univ i).uniformContinuous.comp_cauchySeq hseq
      simpa only [Function.comp_def, Nat.add_succ, WeakArray.derivativeL_smooth] using ht
    have hex (i : Fin d) := ih (fun j => (φ j).direction (EuclideanSpace.single i 1))
      (fun j => ((φ j).direction_tsupport _).trans (hs j)) (hder i)
    choose G hGcd hGlim hGzero using hex
    have hG (i : Fin d) : TendstoUniformly (fun j x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) (G i) atTop :=
      hGlim i [] (by simp)
    have hF (x : Space d) : Tendsto (fun j => φ j x) atTop (𝓝 (F x)) := hFt.tendsto_at x
    have hdF (x : Space d) : HasFDerivAt F (CoordinateDifferential.assembleL d (fun i => G i x)) x :=
      CoordinateDifferential.hasFDerivAt_limit (fun j => (φ j).smooth.differentiable (by simp)) hF hG x
    have hdir (i : Fin d) : (fun x => fderiv ℝ F x (EuclideanSpace.single i 1)) = G i := by
      funext x
      rw [(hdF x).fderiv, CoordinateDifferential.assembleL_single]
    have hcd : ContDiff ℝ k (fun x => CoordinateDifferential.assembleL d (fun i => G i x)) :=
      (CoordinateDifferential.assembleL d).contDiff.comp (contDiff_pi.mpr hGcd)
    refine ⟨F, contDiff_succ_iff_hasFDerivAt.mpr ⟨_, hcd, hdF⟩, ?_, hFz⟩
    intro w hw
    cases w with
    | nil => exact hFt
    | cons i w =>
      have hlen : w.length ≤ k := by simp only [List.length_cons] at hw; omega
      simp only [Sobolev.Test.iterateDirections_cons, iteratedPartial_cons, hdir]
      exact hGlim i w hlen

end SmoothWeakArray
end HotSpots
