import HotSpots.Regularity.Extension.BoxClosureCutoff

/-! Centered coordinate boxes form neighborhoods, and can be chosen with
closure in any prescribed neighborhood, including the zero-dimensional case. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.Rectangles
variable {d : ℕ}

theorem norm_le_sum_abs (x : Space d) : ‖x‖ ≤ ∑ i, |x i| := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    ‖x‖ = ‖∑ i, inner ℝ (e i) x • e i‖ := congrArg norm (e.sum_repr' x).symm
    _ ≤ ∑ i, ‖inner ℝ (e i) x • e i‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, e.orthonormal.norm_eq_one, mul_one]
      simp only [Real.norm_eq_abs, e, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, map_one, one_mul]

theorem fullBox_norm_le {r : ℝ} {x : Space d} (hx : x ∈ fullBox d r) : ‖x‖ ≤ (d : ℝ) * r := by
  apply (norm_le_sum_abs x).trans
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (abs_lt.mpr (hx i)).le)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using ht

theorem exists_fullBox_subset {U : Set (Space d)} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ fullBox d r ⊆ U := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hU
  let r := ε / (d + 1 : ℝ)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hr : 0 < r := div_pos hε hd
  have hrε : (d + 1 : ℝ) * r = ε := by dsimp [r]; field_simp
  refine ⟨r, hr, ?_⟩
  intro x hx
  apply he
  change dist x 0 < ε
  rw [dist_zero_right]
  have hn := fullBox_norm_le hx
  nlinarith only [hn, hrε, hr]

theorem exists_closed_fullBox_subset {U : Set (Space d)} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ closure (fullBox d r) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := exists_fullBox_subset hU
  exact ⟨r / 2, half_pos hr, (closure_fullBox_subset (by linarith : r / 2 < r)).trans hsub⟩

theorem zero_mem_fullBox {r : ℝ} (hr : 0 < r) : (0 : Space d) ∈ fullBox d r := by
  intro i
  exact ⟨by simpa using neg_neg_of_pos hr, hr⟩

end HotSpots.Rectangles
