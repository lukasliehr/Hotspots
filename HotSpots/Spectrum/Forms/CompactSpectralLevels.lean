import HotSpots.Spectrum.Forms.CompactEigenbasis

/-! # Finiteness of spectral levels from compactness -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.CompactSpectrum

open Filter
open scoped Topology

theorem finite_of_separated_totallyBounded {ι X : Type*} [PseudoMetricSpace X]
    (f : ι → X) {K : Set X} (hK : TotallyBounded K) (hf : ∀ i, f i ∈ K)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ dist (f i) (f j)) : Finite ι := by
  classical
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hK (δ / 2) (by positivity)
  have hcenter (i : ι) : ∃ y : s, dist (f i) y < δ / 2 := by
    have h := hcover (hf i)
    simp only [Set.mem_iUnion, Metric.mem_ball] at h
    obtain ⟨y, hy, hdist⟩ := h
    exact ⟨⟨y, hy⟩, hdist⟩
  choose center hcenter using hcenter
  let : Finite s := hs.to_subtype
  apply Finite.of_injective center
  intro i j hij
  by_contra hne
  have h₁ := hcenter i
  have h₂ := hcenter j
  rw [← hij] at h₂
  have ht := dist_triangle (f i) (center i) (f j)
  rw [dist_comm (center i : X) (f j)] at ht
  have := hsep i j hne
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finite_eigenfamily_level {ι : Type*} (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (e : ι → H) (he : Orthonormal ℝ e) (τ : ι → ℝ)
    (hT : ∀ i, T (e i) = τ i • e i) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ τ i}.Finite := by
  let I := {i // δ ≤ τ i}
  have hK := hc.isCompact_closure_image_closedBall 1
  have hm (i : I) : T (e i.val) ∈ closure (T '' Metric.closedBall 0 1) := by
    apply subset_closure
    exact ⟨e i.val, by simp only [Metric.mem_closedBall, dist_zero_right, he.norm_eq_one, le_refl], rfl⟩
  have hsep (i j : I) (hij : i ≠ j) : δ ≤ dist (T (e i.val)) (T (e j.val)) := by
    have hn : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hs : ‖T (e i.val) - T (e j.val)‖ ^ 2 = (τ i.val) ^ 2 + (τ j.val) ^ 2 := by
      rw [hT, hT, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        he.inner_eq_zero hn]
      simp only [norm_smul, Real.norm_eq_abs, he.norm_eq_one, mul_one, mul_zero,
        sub_zero, sq_abs]
    rw [dist_eq_norm]
    have hp := i.property
    have hnorm := norm_nonneg (T (e i.val) - T (e j.val))
    nlinarith [sq_nonneg (τ j.val)]
  have hfin : Finite I := finite_of_separated_totallyBounded (fun i : I => T (e i.val))
    hK.totallyBounded hm hδ hsep
  exact @Set.toFinite ι {i | δ ≤ τ i} hfin

variable [CompleteSpace H]

theorem finite_level (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) {δ : ℝ} (hδ : 0 < δ) :
    {i : Index T | δ ≤ i.1}.Finite :=
  finite_eigenfamily_level T hc (basis T hc hi hs) (basis T hc hi hs).orthonormal
    Sigma.fst (basis_eigen T hc hi hs) hδ

theorem eigenvalue_tendsto_zero (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric)
    (hp : ∀ f, 0 ≤ inner ℝ (T f) f) :
    Tendsto (fun i : Index T => i.1) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(finite_level T hc hi hs hε).compl_mem_cofinite] with i hiε
  have hlt : i.1 < ε := lt_of_not_ge hiε
  simpa only [dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (eigenvalue_pos T hc hi hs hp i)] using hlt

end HotSpots.CompactSpectrum
