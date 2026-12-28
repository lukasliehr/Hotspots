import HotSpots.Spectrum.Forms.FormEigenbasis

/-! # The converse spectral characterization of the form domain -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H ι : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (J : V →L[ℝ] H) (e : HilbertBasis ι ℝ H) (τ : ι → ℝ)
  (hp : ∀ i, 0 < τ i) (hT : ∀ i, resolvent J (e i) = τ i • e i)

include hp hT in
theorem exists_unique_lift_of_summable (hi : Function.Injective J) (f : H)
    (hf : Summable (fun i => (τ i)⁻¹ * (inner ℝ f (e i)) ^ 2)) :
    ∃! u : V, J u = f := by
  let b := formBasis J e τ hp hT hi
  have hm : Memℓp (fun i => (Real.sqrt (τ i))⁻¹ * inner ℝ f (e i)) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      mul_pow, inv_pow, Real.sq_sqrt (hp _).le] using hf
  let a : lp (fun _ : ι => ℝ) 2 := ⟨_, hm⟩
  let u : V := b.repr.symm a
  have hu (i : ι) : inner ℝ u (b i) = (Real.sqrt (τ i))⁻¹ * inner ℝ f (e i) := by
    calc
      _ = inner ℝ (b i) u := real_inner_comm _ _
      _ = b.repr u i := (b.repr_apply_apply u i).symm
      _ = a i := congrArg (fun v : lp (fun _ : ι => ℝ) 2 => v i) (b.repr.apply_symm_apply a)
      _ = _ := rfl
  have hJu : J u = f := by
    apply sub_eq_zero.mp
    apply eq_zero_of_basis_inner e
    intro i
    have hc := hu i
    change inner ℝ u (formBasis J e τ hp hT hi i) = _ at hc
    rw [formBasis_coefficient] at hc
    have he := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hp i)).ne') hc
    rw [inner_sub_left, he, sub_self]
  exact ⟨u, hJu, fun v hv => hi (hv.trans hJu.symm)⟩

include hp hT in
theorem mem_range_iff_summable (hi : Function.Injective J) (f : H) :
    f ∈ Set.range J ↔ Summable (fun i => (τ i)⁻¹ * (inner ℝ f (e i)) ^ 2) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (form_parseval J e τ hp hT hi u).summable
  · intro hf
    obtain ⟨u, hu, _⟩ := exists_unique_lift_of_summable J e τ hp hT hi f hf
    exact ⟨u, hu⟩

end HotSpots.Variational
