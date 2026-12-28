import HotSpots.Core.Interval.ConstantDriftTrig

/-! The actual root of 4 k + arctan k = pi and the normalized explicit
mixed solution for drift 2 on [0,4]. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.IntervalBaseline

def phase (k : ℝ) : ℝ := 4 * k + Real.arctan k

theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

theorem phase_strictMono : StrictMono phase := by
  intro x y hxy
  have h := Real.arctan_strictMono hxy
  unfold phase
  linarith

theorem exists_unique_root : ∃! k : ℝ, k ∈ Ioo 0 (Real.pi / 4) ∧ phase k = Real.pi := by
  have hp : 0 < Real.pi / 4 := div_pos Real.pi_pos (by norm_num)
  have hlow : phase 0 < Real.pi := by simpa [phase] using Real.pi_pos
  have hhigh : Real.pi < phase (Real.pi / 4) := by
    have h := Real.arctan_pos.mpr hp
    unfold phase
    linarith
  obtain ⟨k, hk, he⟩ := intermediate_value_Ioo hp.le phase_continuous.continuousOn ⟨hlow, hhigh⟩
  refine ⟨k, ⟨hk, he⟩, ?_⟩
  intro z hz
  exact phase_strictMono.injective (hz.2.trans he.symm)

def root : ℝ := exists_unique_root.exists.choose

theorem root_spec : root ∈ Ioo 0 (Real.pi / 4) ∧ phase root = Real.pi :=
  exists_unique_root.exists.choose_spec

theorem root_pos : 0 < root := root_spec.1.1
theorem root_lt_pi_div_four : root < Real.pi / 4 := root_spec.1.2
theorem root_equation : 4 * root + Real.arctan root = Real.pi := root_spec.2

theorem root_eq_of_phase {k : ℝ} (hk : phase k = Real.pi) : k = root :=
  phase_strictMono.injective (hk.trans root_spec.2.symm)

theorem root_lt_one : root < 1 := by linarith [root_lt_pi_div_four, Real.pi_lt_four]

def eigenvalue : ℝ := 1 + root ^ 2

theorem eigenvalue_bounds : 1 < eigenvalue ∧ eigenvalue < min (1 + Real.pi ^ 2 / 16) 2 := by
  have hsq := (sq_lt_sq₀ root_pos.le (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).le).mpr
    root_lt_pi_div_four
  have hsq1 := (sq_lt_sq₀ root_pos.le (by norm_num : (0 : ℝ) ≤ 1)).mpr root_lt_one
  unfold eigenvalue
  constructor
  · nlinarith [sq_pos_of_pos root_pos]
  · apply lt_min
    · norm_num [div_pow] at hsq
      linarith
    · nlinarith

theorem sin_root_four_pos : 0 < Real.sin (root * 4) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos root_pos (by norm_num))
    (by linarith [root_lt_pi_div_four])

theorem endpoint_phase_identity : Real.sin (root * 4) + root * Real.cos (root * 4) = 0 := by
  have he : root * 4 = Real.pi - Real.arctan root := by linarith [root_equation]
  rw [he, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_arctan, Real.cos_arctan]
  ring

def coefficient : ℝ := Real.exp (-4) / Real.sin (root * 4)
def phi : ℝ → ℝ := ConstantDrift.trigMode 1 root 0 coefficient

theorem coefficient_pos : 0 < coefficient := div_pos (Real.exp_pos _) sin_root_four_pos

theorem phi_formula (x : ℝ) : phi x = Real.exp (x - 4) * Real.sin (root * x) / Real.sin (root * 4) := by
  unfold phi ConstantDrift.trigMode coefficient
  rw [Real.exp_sub, Real.exp_neg]
  simp only [one_mul, zero_mul, zero_add]
  ring

theorem phi_smooth : ContDiff ℝ ∞ phi := ConstantDrift.trigMode_smooth 1 root 0 coefficient

theorem phi_left : phi 0 = 0 := ConstantDrift.trigMode_zero 1 root 0 coefficient

theorem phi_right : phi 4 = 1 := by
  rw [phi_formula]
  simp only [sub_self, Real.exp_zero, one_mul, div_self sin_root_four_pos.ne']

theorem phi_right_neumann : deriv phi 4 = 0 := by
  change deriv (ConstantDrift.trigMode 1 root 0 coefficient) 4 = 0
  rw [ConstantDrift.deriv_trigMode]
  unfold ConstantDrift.trigMode
  simp only [one_mul, mul_zero, zero_add, sub_zero]
  have he := endpoint_phase_identity
  calc
    _ = Real.exp 4 * coefficient * (Real.sin (root * 4) + root * Real.cos (root * 4)) := by ring
    _ = 0 := by rw [he, mul_zero]

theorem phi_equation (x : ℝ) : -deriv (deriv phi) x + 2 * deriv phi x = eigenvalue * phi x := by
  simpa only [one_pow, mul_one, eigenvalue, phi] using
    ConstantDrift.trigMode_equation 1 root 0 coefficient x

theorem phi_positive {x : ℝ} (hx : x ∈ Ioc 0 4) : 0 < phi x := by
  rw [phi_formula]
  apply div_pos (mul_pos (Real.exp_pos _) _) sin_root_four_pos
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos root_pos hx.1)
    ((mul_le_mul_of_nonneg_left hx.2 root_pos.le).trans_lt (by linarith [root_lt_pi_div_four]))

end HotSpots.IntervalBaseline
