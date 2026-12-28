import HotSpots.Sobolev.Compactness.ConvexCellPoincare

/-! Open Euclidean mesh cells, their null faces, and their diameter bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.Grid

variable {d : ℕ}

abbrev Index (d : ℕ) := Fin d → ℤ

def cube (ℓ : ℝ) (z : Index d) : Set (Space d) :=
  {x | ∀ i, (z i : ℝ) * ℓ < x i ∧ x i < ((z i : ℝ) + 1) * ℓ}

def index (ℓ : ℝ) (x : Space d) : Index d := fun i => ⌊x i / ℓ⌋

theorem cube_isOpen (ℓ : ℝ) (z : Index d) : IsOpen (cube ℓ z) := by
  have he : cube ℓ z = ⋂ i, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) ⁻¹'
      Ioo ((z i : ℝ) * ℓ) (((z i : ℝ) + 1) * ℓ) := by
    ext x
    simp [cube]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous

theorem cube_convex (ℓ : ℝ) (z : Index d) : Convex ℝ (cube ℓ z) := by
  have he : cube ℓ z = ⋂ i, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) ⁻¹'
      Ioo ((z i : ℝ) * ℓ) (((z i : ℝ) + 1) * ℓ) := by
    ext x
    simp [cube]
  rw [he]
  exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).toLinearMap

theorem index_of_mem {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Index d} {x : Space d}
    (hx : x ∈ cube ℓ z) : index ℓ x = z := by
  funext i
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hℓ).mpr (hx i).1.le, (div_lt_iff₀ hℓ).mpr (hx i).2⟩

theorem cubes_disjoint {ℓ : ℝ} (hℓ : 0 < ℓ) {z w : Index d} (hzw : z ≠ w) :
    Disjoint (cube ℓ z) (cube ℓ w) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hzw ((index_of_mem hℓ hx).symm.trans (index_of_mem hℓ hy))

theorem coordinate_ae_ne (i : Fin d) (c : ℝ) : ∀ᵐ x : Space d ∂volume, x i ≠ c := by
  have h : ∀ᵐ x : Fin d → ℝ ∂volume, x i ≠ c := Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i c
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h

theorem ae_mem_cube_index {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ x : Space d ∂volume, x ∈ cube ℓ (index ℓ x) := by
  have h : ∀ᵐ x : Space d ∂volume, ∀ i : Fin d, ∀ k : ℤ, x i ≠ (k : ℝ) * ℓ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => coordinate_ae_ne i _
  filter_upwards [h] with x hx
  intro i
  have hlo := (le_div_iff₀ hℓ).mp (Int.floor_le (x i / ℓ))
  have hhi := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (x i / ℓ))
  exact ⟨lt_of_le_of_ne hlo (hx i _).symm, hhi⟩

theorem cube_dist_sq_le {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Index d} {x y : Space d}
    (hx : x ∈ cube ℓ z) (hy : y ∈ cube ℓ z) : dist x y ^ 2 ≤ (d : ℝ) * ℓ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, ℓ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hxi := hx i
      have hyi := hy i
      have hi : |x i - y i| ≤ ℓ := (abs_lt.mpr ⟨by linarith, by linarith⟩).le
      have hs := (sq_le_sq₀ (abs_nonneg _) hℓ.le).mpr hi
      simpa only [PiLp.sub_apply, sq_abs] using hs
    _ = _ := by simp

theorem cube_dist_le {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Index d} {x y : Space d}
    (hx : x ∈ cube ℓ z) (hy : y ∈ cube ℓ z) : dist x y ≤ Real.sqrt d * ℓ := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hℓ.le)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact cube_dist_sq_le hℓ hx hy

theorem index_image_finite {K : Set (Space d)} (hb : Bornology.IsBounded K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : (index ℓ '' K).Finite := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  apply (Set.Finite.pi' (fun _ : Fin d => Set.finite_Icc ⌊-R / ℓ⌋ ⌊R / ℓ⌋)).subset
  rintro z ⟨x, hx, rfl⟩ i
  have hxi : |x i| ≤ R := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans (hR x hx)
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hxi).1 hℓ.le),
    Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hxi).2 hℓ.le)⟩

def cell (K : Set (Space d)) (ℓ : ℝ) (z : Index d) : Set (Space d) := K ∩ cube ℓ z

theorem nonempty_cells_finite {K : Set (Space d)} (hb : Bornology.IsBounded K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : {z : Index d | (cell K ℓ z).Nonempty}.Finite := by
  apply (index_image_finite hb hℓ).subset
  rintro z ⟨x, hx⟩
  exact ⟨x, hx.1, index_of_mem hℓ hx.2⟩

def cells {K : Set (Space d)} (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Finset (Index d) := (nonempty_cells_finite hb hℓ).toFinset

theorem mem_cells {K : Set (Space d)} (hb : Bornology.IsBounded K) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (z : Index d) : z ∈ cells hb hℓ ↔ (cell K ℓ z).Nonempty := Set.Finite.mem_toFinset _

theorem cell_isOpen {K : Set (Space d)} (hK : IsOpen K) (ℓ : ℝ) (z : Index d) :
    IsOpen (cell K ℓ z) := hK.inter (cube_isOpen ℓ z)

theorem cell_convex {K : Set (Space d)} (hK : Convex ℝ K) (ℓ : ℝ) (z : Index d) :
    Convex ℝ (cell K ℓ z) := hK.inter (cube_convex ℓ z)

theorem cells_pairwise_disjoint (K : Set (Space d)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Pairwise fun z w : Index d => Disjoint (cell K ℓ z) (cell K ℓ w) := by
  intro z w hzw
  exact (cubes_disjoint hℓ hzw).mono inter_subset_right inter_subset_right

theorem ae_mem_cell {K : Set (Space d)} (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ x ∂volume.restrict K, ∃ z ∈ cells hb hℓ, x ∈ cell K ℓ z := by
  filter_upwards [ae_restrict_mem hK, ae_restrict_of_ae (ae_mem_cube_index hℓ)] with x hx hcube
  refine ⟨index ℓ x, (mem_cells hb hℓ _).mpr ⟨x, hx, hcube⟩, hx, hcube⟩

end HotSpots.Grid
