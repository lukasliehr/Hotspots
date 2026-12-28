import HotSpots.Sobolev.Cylinder.WeakTranslation
import HotSpots.Sobolev.Interval.RealWeakDerivative

/-! Translate arbitrary real interval weak pairs and within derivatives,
with exact transport of both endpoint-inclusive derivative hypotheses. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.RealLine

theorem HasWeakDerivative.comp_add {K : Set ℝ} {f g : ℝ → ℝ}
    (hf : HasWeakDerivative K f g) (a : ℝ) :
    HasWeakDerivative ((fun x => x + a) ⁻¹' K) (fun x => f (x + a)) (fun x => g (x + a)) := by
  apply weakDerivative_iff_gradient.mpr
  have hi := (weakDerivative_iff_gradient.mp hf).translate (point a)
  have he : ((fun x => x + point a) ⁻¹' coordinate ⁻¹' K) =
      coordinate ⁻¹' (fun x => x + a) ⁻¹' K := by
    ext x
    simp only [mem_preimage, map_add, coordinate_point]
  dsimp only [Translation.domain] at hi
  rw [he] at hi
  simpa only [Function.comp_def, map_add, coordinate_point] using hi

theorem HasWeakDerivative.translate_interval {a b : ℝ} {f g : ℝ → ℝ}
    (hf : HasWeakDerivative (Ioo a b) f g) :
    HasWeakDerivative (Ioo 0 (b - a)) (fun x => f (x + a)) (fun x => g (x + a)) := by
  have he : ((fun x => x + a) ⁻¹' Ioo a b) = Ioo 0 (b - a) := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  simpa only [he] using hf.comp_add a

theorem add_mapsTo_closed_interval (a b : ℝ) : MapsTo (fun x => x + a) (Icc 0 (b - a)) (Icc a b) := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem contDiffOn_add_interval {a b : ℝ} {F : ℝ → ℝ} {n : ℕ∞ω}
    (hF : ContDiffOn ℝ n F (Icc a b)) : ContDiffOn ℝ n (fun x => F (x + a)) (Icc 0 (b - a)) :=
  hF.comp (show ContDiff ℝ n (fun x : ℝ => x + a) from contDiff_id.add contDiff_const).contDiffOn
    (add_mapsTo_closed_interval a b)

theorem derivWithin_add_interval {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Icc a b)) {x : ℝ} (hx : x ∈ Icc 0 (b - a)) :
    derivWithin (fun y => F (y + a)) (Icc 0 (b - a)) x = derivWithin F (Icc a b) (x + a) := by
  have hd := ((hF (x + a) (add_mapsTo_closed_interval a b hx)).hasDerivWithinAt).comp x
    ((hasDerivWithinAt_id x (Icc 0 (b - a))).add_const a) (add_mapsTo_closed_interval a b)
  have hd' : HasDerivWithinAt (fun y => F (y + a)) (derivWithin F (Icc a b) (x + a))
      (Icc 0 (b - a)) x := by simpa only [Function.comp_def, mul_one, id_eq] using hd
  exact hd'.derivWithin ((uniqueDiffOn_Icc (sub_pos.mpr hab)).uniqueDiffWithinAt hx)

theorem second_derivWithin_add_interval {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc a b)) {x : ℝ} (hx : x ∈ Icc 0 (b - a)) :
    derivWithin (derivWithin (fun y => F (y + a)) (Icc 0 (b - a))) (Icc 0 (b - a)) x =
      derivWithin (derivWithin F (Icc a b)) (Icc a b) (x + a) := by
  have hd : DifferentiableOn ℝ F (Icc a b) := hF.differentiableOn (by norm_num)
  have he : EqOn (derivWithin (fun y => F (y + a)) (Icc 0 (b - a)))
      (fun y => derivWithin F (Icc a b) (y + a)) (Icc 0 (b - a)) :=
    fun _ hy => derivWithin_add_interval hab hd hy
  rw [derivWithin_congr he (he hx)]
  have hF' : ContDiffOn ℝ 1 (derivWithin F (Icc a b)) (Icc a b) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hF).2.2
  exact derivWithin_add_interval hab (hF'.differentiableOn (by norm_num)) hx

end HotSpots.RealLine
