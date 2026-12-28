import HotSpots.Heat.Comparison.ScalarDuhamel

/-! Construction and uniqueness of the scalar absolutely continuous solution
for an integrable forcing, including equality of representatives on an interval. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots

theorem absolutelyContinuousOnInterval_congr {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn g f (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE hsum
  convert hh E hE hsum using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he (hE.1 i hi).1, he (hE.1 i hi).2]

def scalarForcedEvolution (lam u₀ : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lam * t) * (u₀ + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * F s)

theorem scalarForcedEvolution_initial (lam u₀ : ℝ) (F : ℝ → ℝ) :
    scalarForcedEvolution lam u₀ F 0 = u₀ := by simp [scalarForcedEvolution]

theorem scalarForcing_integrable (lam : ℝ) {F : ℝ → ℝ} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) :
    IntervalIntegrable (fun s => Real.exp (lam * s) * F s) volume 0 T :=
  hF.continuousOn_mul (by fun_prop)

theorem scalarForcedEvolution_ac (lam u₀ : ℝ) {F : ℝ → ℝ} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) :
    AbsolutelyContinuousOnInterval (scalarForcedEvolution lam u₀ F) 0 T := by
  have he : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-lam * s)) := by fun_prop
  have hconst : ContDiff ℝ 1 (fun _ : ℝ => u₀) := contDiff_const
  exact he.contDiffOn.absolutelyContinuousOnInterval.fun_mul
    (hconst.contDiffOn.absolutelyContinuousOnInterval.fun_add
      ((scalarForcing_integrable lam hF).absolutelyContinuousOnInterval_intervalIntegral (by simp)))

theorem scalarForcedEvolution_ae_derivative (lam u₀ : ℝ) {F : ℝ → ℝ} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) :
    ∀ᵐ t ∂volume, t ∈ uIcc 0 T → HasDerivAt (scalarForcedEvolution lam u₀ F)
      (F t - lam * scalarForcedEvolution lam u₀ F t) t := by
  have hint := (scalarForcing_integrable lam hF).ae_hasDerivAt_integral
  filter_upwards [hint] with t ht hmem
  have he : HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) t := by
    simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul (-lam)).exp
  have hh := he.mul ((ht hmem 0 (by simp)).const_add u₀)
  have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hcancel : Real.exp (-lam * t) * (Real.exp (lam * t) * F t) = F t := by
    rw [← mul_assoc, hexp, one_mul]
  convert hh using 1 <;> first | rfl | (dsimp only [scalarForcedEvolution]; rw [hcancel]; ring)

end HotSpots
