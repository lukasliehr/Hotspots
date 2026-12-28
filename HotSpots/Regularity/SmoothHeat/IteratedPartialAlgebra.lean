import HotSpots.Regularity.Extension.FiniteUniformJetLimit

/-! Ordinary finite coordinate jets preserve finite smoothness and are
linear on functions having the required finite differentiability. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {d k m : ℕ} {f g : Space d → ℝ}

theorem iteratedPartial_append_single (f : Space d → ℝ) (w : List (Fin d)) (i : Fin d) :
    iteratedPartial f (w ++ [i]) =
      fun x => fderiv ℝ (iteratedPartial f w) x (EuclideanSpace.single i 1) := by
  simp only [iteratedPartial, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem iteratedPartial_contDiff (hf : ContDiff ℝ m f) (w : List (Fin d))
    (hw : w.length + k ≤ m) : ContDiff ℝ k (iteratedPartial f w) := by
  induction w generalizing m f with
  | nil => exact hf.of_le (by exact_mod_cast (show k ≤ m by simpa using hw))
  | cons i w ih =>
    have hm : 1 ≤ m := by simp only [List.length_cons] at hw; omega
    have hd : ContDiff ℝ ((m - 1 : ℕ) : ℕ∞ω) (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := ((m - 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (show (m - 1) + 1 ≤ m by omega))).clm_apply contDiff_const
    exact ih hd (by simp only [List.length_cons] at hw; omega)

theorem iteratedPartial_add (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (w : List (Fin d)) (hw : w.length ≤ m) :
    iteratedPartial (f + g) w = iteratedPartial f w + iteratedPartial g w := by
  induction w generalizing m f g with
  | nil => rfl
  | cons i w ih =>
    have hm : 1 ≤ m := by simp only [List.length_cons] at hw; omega
    have hf1 := hf.differentiable (by exact_mod_cast (show m ≠ 0 by omega))
    have hg1 := hg.differentiable (by exact_mod_cast (show m ≠ 0 by omega))
    have he : (fun x => fderiv ℝ (f + g) x (EuclideanSpace.single i 1)) =
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) +
        (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) := by
      funext x
      rw [fderiv_add (hf1 x) (hg1 x)]
      rfl
    simp only [iteratedPartial_cons, he]
    apply ih (m := m - 1)
    · exact (hf.fderiv_right (m := ((m - 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (show (m - 1) + 1 ≤ m by omega))).clm_apply contDiff_const
    · exact (hg.fderiv_right (m := ((m - 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (show (m - 1) + 1 ≤ m by omega))).clm_apply contDiff_const
    · simp only [List.length_cons] at hw
      omega

theorem iteratedPartial_smul (hf : ContDiff ℝ m f) (c : ℝ)
    (w : List (Fin d)) (hw : w.length ≤ m) :
    iteratedPartial (c • f) w = c • iteratedPartial f w := by
  induction w generalizing m f with
  | nil => rfl
  | cons i w ih =>
    have hm : 1 ≤ m := by simp only [List.length_cons] at hw; omega
    have hf1 := hf.differentiable (by exact_mod_cast (show m ≠ 0 by omega))
    have he : (fun x => fderiv ℝ (c • f) x (EuclideanSpace.single i 1)) =
        c • (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      funext x
      rw [fderiv_const_smul (hf1 x)]
      rfl
    simp only [iteratedPartial_cons, he]
    apply ih (m := m - 1)
    · exact (hf.fderiv_right (m := ((m - 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast (show (m - 1) + 1 ≤ m by omega))).clm_apply contDiff_const
    · simp only [List.length_cons] at hw
      omega

end HotSpots
