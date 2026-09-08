import HotSpots.Foundations.BoundedC2

/-! The actual smooth statistic cutoff, with bounded first and second derivatives.
Blueprint: `lem:core-cutoff-construction`.
-/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal

namespace HotSpots.CoreCutoff

def profile (a b : ℝ) (i : Fin 3) (p : Space 3) : ℝ :=
  Real.smoothTransition (a * p i + b)

theorem profile_contDiff (a b : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (profile a b i) := by
  have h : ContDiff ℝ ∞ (fun p : Space 3 => a * p i + b) :=
    (contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff).add contDiff_const
  exact Real.smoothTransition.contDiff.comp h

theorem profile_boundedC2 (a b : ℝ) (i : Fin 3) : BoundedC2 (profile a b i) :=
  BoundedC2.transition_affine (a • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i) b

theorem profile_mem_Icc (a b : ℝ) (i : Fin 3) (p : Space 3) :
    profile a b i p ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

def theta (β d : ℝ) (p : Space 3) : ℝ :=
  1 - (1 - profile 4 (-5) 0 p) * (1 - profile (2 / β) 1 1 p) *
    (1 - profile (-4 / d) 3 2 p)

theorem contDiff (β d : ℝ) : ContDiff ℝ ∞ (theta β d) :=
  contDiff_const.sub (((contDiff_const.sub (profile_contDiff 4 (-5) 0)).mul
    (contDiff_const.sub (profile_contDiff (2 / β) 1 1))).mul
      (contDiff_const.sub (profile_contDiff (-4 / d) 3 2)))

theorem boundedC2 (β d : ℝ) : BoundedC2 (theta β d) :=
  (BoundedC2.const 1).sub ((((BoundedC2.const 1).sub (profile_boundedC2 4 (-5) 0)).mul
    ((BoundedC2.const 1).sub (profile_boundedC2 (2 / β) 1 1))).mul
      ((BoundedC2.const 1).sub (profile_boundedC2 (-4 / d) 3 2)))

theorem derivative_bounds (β d : ℝ) : ∃ C₁ C₂ : ℝ≥0,
    (∀ p, ‖fderiv ℝ (theta β d) p‖ ≤ (C₁ : ℝ)) ∧
      (∀ p, ‖fderiv ℝ (fderiv ℝ (theta β d)) p‖ ≤ (C₂ : ℝ)) :=
  (boundedC2 β d).derivative_bounds

theorem mem_Icc (β d : ℝ) (p : Space 3) : theta β d p ∈ Icc (0 : ℝ) 1 := by
  have h₁ := profile_mem_Icc 4 (-5) 0 p
  have h₂ := profile_mem_Icc (2 / β) 1 1 p
  have h₃ := profile_mem_Icc (-4 / d) 3 2 p
  have ha : (1 - profile 4 (-5) 0 p) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [h₁.1, h₁.2]
  have hb : (1 - profile (2 / β) 1 1 p) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [h₂.1, h₂.2]
  have hc : (1 - profile (-4 / d) 3 2 p) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [h₃.1, h₃.2]
  have hab0 := mul_nonneg ha.1 hb.1
  have hab1 : (1 - profile 4 (-5) 0 p) * (1 - profile (2 / β) 1 1 p) ≤ 1 := by
    simpa using mul_le_mul ha.2 hb.2 hb.1 zero_le_one
  have habc0 := mul_nonneg hab0 hc.1
  have habc1 : (1 - profile 4 (-5) 0 p) * (1 - profile (2 / β) 1 1 p) *
      (1 - profile (-4 / d) 3 2 p) ≤ 1 := by
    simpa using mul_le_mul hab1 hc.2 hc.1 zero_le_one
  constructor <;> dsimp [theta] <;> linarith

theorem zero {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) {p : Space 3}
    (hm : p 0 ≤ 5 / 4) (hz : p 1 ≤ -β / 2) (hr : 3 * d / 4 ≤ p 2) :
    theta β d p = 0 := by
  have h₁ : profile 4 (-5) 0 p = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₂ : profile (2 / β) 1 1 p = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have he : (2 / β) * p 1 + 1 = (2 * p 1 + β) / β := by field_simp
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
  have h₃ : profile (-4 / d) 3 2 p = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have he : (-4 / d) * p 2 + 3 = (3 * d - 4 * p 2) / d := by field_simp; ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  simp [theta, h₁, h₂, h₃]

theorem one {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) {p : Space 3}
    (hp : 3 / 2 ≤ p 0 ∨ 0 ≤ p 1 ∨ p 2 ≤ d / 2) : theta β d p = 1 := by
  rcases hp with hm | hz | hr
  · have h : profile 4 (-5) 0 p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [theta, h]
  · have h : profile (2 / β) 1 1 p = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : 0 ≤ (2 / β) * p 1 := mul_nonneg (by positivity) hz
      linarith
    simp [theta, h]
  · have h : profile (-4 / d) 3 2 p = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have he : (-4 / d) * p 2 + 3 = (3 * d - 4 * p 2) / d := by field_simp; ring
      rw [he, le_div_iff₀ hd]
      linarith
    simp [theta, h]

def radius (c d : ℝ) : ℝ := (1 / 2) * min (1 / 2) (min (c / 2) (d / 6))

theorem radius_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < radius c d := by
  unfold radius
  positivity

theorem radius_bounds (c d : ℝ) : radius c d ≤ 1 / 4 ∧ radius c d ≤ c / 4 ∧
    radius c d ≤ d / 12 := by
  have h₁ := min_le_left (1 / 2 : ℝ) (min (c / 2) (d / 6))
  have h₂ := (min_le_right (1 / 2 : ℝ) (min (c / 2) (d / 6))).trans (min_le_left _ _)
  have h₃ := (min_le_right (1 / 2 : ℝ) (min (c / 2) (d / 6))).trans (min_le_right _ _)
  unfold radius
  constructor
  · linarith
  constructor <;> linarith

theorem one_on_coordinate_box {β d c : ℝ} (hβ : 0 < β) (hd : 0 < d) (hc : 0 < c)
    {p q : Space 3} (hp : 2 ≤ p 0 ∨ c / 2 ≤ p 1 ∨ p 2 ≤ d / 3)
    (hq : ∀ i, |q i - p i| < radius c d) : theta β d q = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := radius_bounds c d
  apply one hβ hd
  rcases hp with hm | hz | hr
  · left
    have h := (abs_lt.mp (hq 0)).1
    linarith
  · right; left
    have h := (abs_lt.mp (hq 1)).1
    linarith
  · right; right
    have h := (abs_lt.mp (hq 2)).2
    linarith

/-- The norm here is the maximum norm on the coordinate function `Fin 3 → ℝ`. -/
theorem one_on_max_norm_ball {β d c : ℝ} (hβ : 0 < β) (hd : 0 < d) (hc : 0 < c)
    {p q : Space 3} (hp : 2 ≤ p 0 ∨ c / 2 ≤ p 1 ∨ p 2 ≤ d / 3)
    (hq : ‖(fun i : Fin 3 => q i - p i)‖ < radius c d) : theta β d q = 1 := by
  apply one_on_coordinate_box hβ hd hc hp
  intro i
  simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm (fun i : Fin 3 => q i - p i) i).trans_lt hq

/-- The full cutoff construction, including a uniform neighborhood inside each cold plateau. -/
theorem exists_cutoff {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    ∃ Θ : Space 3 → ℝ, ContDiff ℝ ∞ Θ ∧ (∀ p, Θ p ∈ Icc (0 : ℝ) 1) ∧
      (∃ C₁ C₂ : ℝ≥0, (∀ p, ‖fderiv ℝ Θ p‖ ≤ (C₁ : ℝ)) ∧
        (∀ p, ‖fderiv ℝ (fderiv ℝ Θ) p‖ ≤ (C₂ : ℝ))) ∧
      (∀ p, p 0 ≤ 5 / 4 → p 1 ≤ -β / 2 → 3 * d / 4 ≤ p 2 → Θ p = 0) ∧
      (∀ p, (3 / 2 ≤ p 0 ∨ 0 ≤ p 1 ∨ p 2 ≤ d / 2) → Θ p = 1) ∧
      (∀ c, 0 < c → ∀ p q : Space 3, (2 ≤ p 0 ∨ c / 2 ≤ p 1 ∨ p 2 ≤ d / 3) →
        ‖(fun i : Fin 3 => q i - p i)‖ < radius c d → Θ q = 1) := by
  exact ⟨theta β d, contDiff β d, mem_Icc β d, derivative_bounds β d,
    fun _ => zero hβ hd, fun _ => one hβ hd, fun _ hc _ _ => one_on_max_norm_ball hβ hd hc⟩

end HotSpots.CoreCutoff
