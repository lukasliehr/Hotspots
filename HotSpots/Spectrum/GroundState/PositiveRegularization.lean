import HotSpots.Sobolev.Calculus.BoundedC1Chain

/-! Globally C1 reciprocal and logarithm extensions with bounded derivatives.
They are constructed as primitives of continuous clipped coefficients. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.PositiveRegularization

def primitive (c : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ := c + ∫ t in (0 : ℝ)..s, F t

theorem primitive_hasDerivAt (c : ℝ) {F : ℝ → ℝ} (hF : Continuous F) (s : ℝ) :
    HasDerivAt (primitive c F) (F s) s :=
  (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 s)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add c

theorem primitive_contDiff (c : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    ContDiff ℝ 1 (primitive c F) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (primitive_hasDerivAt c hF s).differentiableAt, ?_⟩
  have he : deriv (primitive c F) = F := funext fun s => (primitive_hasDerivAt c hF s).deriv
  rwa [he]

def coefficient (ε s : ℝ) : ℝ := (max s 0 + ε)⁻¹

theorem coefficient_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (coefficient ε) := by
  apply ((continuous_id.max continuous_const).add continuous_const).inv₀
  intro s
  exact (by linarith [le_max_right s 0] : 0 < max s 0 + ε).ne'

theorem coefficient_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ coefficient ε s := by
  unfold coefficient
  positivity

theorem coefficient_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : coefficient ε s ≤ ε⁻¹ := by
  simpa only [coefficient, one_div] using
    one_div_le_one_div_of_le hε (by linarith [le_max_right s 0] : ε ≤ max s 0 + ε)

theorem coefficient_of_nonneg (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    coefficient ε s = (s + ε)⁻¹ := by rw [coefficient, max_eq_left hs]

def logarithm (ε : ℝ) : ℝ → ℝ := primitive (Real.log ε) (coefficient ε)
def reciprocal (ε : ℝ) : ℝ → ℝ := primitive ε⁻¹ (fun s => -(coefficient ε s) ^ 2)

theorem logarithm_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (logarithm ε) (coefficient ε s) s :=
  primitive_hasDerivAt _ (coefficient_continuous hε) s

theorem reciprocal_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (reciprocal ε) (-(coefficient ε s) ^ 2) s :=
  primitive_hasDerivAt _ ((coefficient_continuous hε).pow 2).neg s

theorem logarithm_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (logarithm ε) :=
  primitive_contDiff _ (coefficient_continuous hε)

theorem reciprocal_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (reciprocal ε) :=
  primitive_contDiff _ ((coefficient_continuous hε).pow 2).neg

theorem logarithm_deriv_bound {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖deriv (logarithm ε) s‖ ≤ ε⁻¹ := by
  rw [(logarithm_hasDerivAt hε s).deriv, Real.norm_eq_abs, abs_of_nonneg (coefficient_nonneg hε s)]
  exact coefficient_le hε s

theorem reciprocal_deriv_bound {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖deriv (reciprocal ε) s‖ ≤ (ε⁻¹) ^ 2 := by
  rw [(reciprocal_hasDerivAt hε s).deriv, norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (coefficient_nonneg hε s) (inv_nonneg.mpr hε.le)).mpr (coefficient_le hε s)

theorem logarithm_of_nonneg {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    logarithm ε s = Real.log (s + ε) := by
  have hder : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun z => Real.log (z + ε)) (coefficient ε t) t := by
    intro t ht
    have ht0 : 0 ≤ t := (uIcc_of_le hs ▸ ht).1
    rw [coefficient_of_nonneg ε ht0]
    have hp : t + ε ≠ 0 := (add_pos_of_nonneg_of_pos ht0 hε).ne'
    convert (Real.hasDerivAt_log hp).comp t ((hasDerivAt_id t).add_const ε) using 1 <;>
      first | rfl | simp only [mul_one]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((coefficient_continuous hε).intervalIntegrable 0 s)
  simp only [zero_add] at hi
  dsimp [logarithm, primitive]
  rw [hi]
  ring

theorem reciprocal_of_nonneg {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    reciprocal ε s = (s + ε)⁻¹ := by
  have hder : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun z => (z + ε)⁻¹) (-(coefficient ε t) ^ 2) t := by
    intro t ht
    have ht0 : 0 ≤ t := (uIcc_of_le hs ▸ ht).1
    rw [coefficient_of_nonneg ε ht0]
    have hp : t + ε ≠ 0 := (add_pos_of_nonneg_of_pos ht0 hε).ne'
    convert ((hasDerivAt_id t).add_const ε).inv hp using 1 <;>
      first | rfl | simp only [div_eq_mul_inv, neg_mul, one_mul, inv_pow, id_eq]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (((coefficient_continuous hε).pow 2).neg.intervalIntegrable 0 s)
  simp only [zero_add] at hi
  dsimp [reciprocal, primitive]
  rw [hi]
  ring

end HotSpots.PositiveRegularization
