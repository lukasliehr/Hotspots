import HotSpots.Spectrum.Forms.VariationalResolvent

/-! Transport of the full variational eigenidentity through a constructed
extension and a decomposition of every full test. Scalar and energy pairings
may share any nonzero scaling factor. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H E F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem energy_add_right (J : V →L[ℝ] H) (u v w : V) :
    energy J u (v + w) = energy J u v + energy J u w := by
  simp only [energy, map_add, inner_add_right]
  ring

theorem nonzero_iff_of_inner_scaling (c : ℝ) (hc : c ≠ 0) (x : H) (y : F)
    (h : inner ℝ x x = c * inner ℝ y y) : x ≠ 0 ↔ y ≠ 0 := by
  constructor
  · intro hx hy
    apply hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [h, hy, inner_zero_left, mul_zero]
  · intro hy hx
    apply hy
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    apply (mul_eq_zero.mp ?_).resolve_left hc
    rw [← h, hx, inner_zero_left]

theorem scalar_pairing_of_decomposition (K : E →L[ℝ] F) (x p q v : E)
    (hv : p + q = v) (hq : inner ℝ (K x) (K q) = 0) :
    inner ℝ (K x) (K v) = inner ℝ (K x) (K p) := by
  rw [← hv, map_add, inner_add_right, hq, add_zero]

theorem energy_of_decomposition (K : E →L[ℝ] F) (x p q v : E)
    (hv : p + q = v) (hq : energy K x q = 0) : energy K x v = energy K x p := by
  rw [← hv, energy_add_right, hq, add_zero]

variable (J : V →L[ℝ] H) (K : E →L[ℝ] F) (T : V →L[ℝ] E)
  (c : ℝ) (hc : c ≠ 0)
  (hs : ∀ u v, inner ℝ (K (T u)) (K (T v)) = c * inner ℝ (J u) (J v))
  (he : ∀ u v, energy K (T u) (T v) = c * energy J u v)

include hc hs he in
theorem eigen_restrict_extension {ν : ℝ} {u : V} (hu : IsEigenfunction K ν (T u)) :
    IsEigenfunction J ν u := by
  refine ⟨(nonzero_iff_of_inner_scaling c hc (K (T u)) (J u) (hs u u)).mp hu.1, ?_⟩
  intro v
  have hw := hu.2 (T v)
  rw [he, hs] at hw
  apply mul_left_cancel₀ hc
  calc
    _ = ν * (c * inner ℝ (J u) (J v)) := hw
    _ = _ := by ring

include hc hs he in
theorem eigen_extend_of_decomposition (P Q : E →L[ℝ] E) (hdecomp : ∀ v, P v + Q v = v)
    (honto : ∀ v, ∃ w, T w = P v)
    (hzs : ∀ u v, inner ℝ (K (T u)) (K (Q v)) = 0)
    (hze : ∀ u v, energy K (T u) (Q v) = 0)
    {ν : ℝ} {u : V} (hu : IsEigenfunction J ν u) : IsEigenfunction K ν (T u) := by
  refine ⟨(nonzero_iff_of_inner_scaling c hc (K (T u)) (J u) (hs u u)).mpr hu.1, ?_⟩
  intro v
  obtain ⟨w, hw⟩ := honto v
  have hscalar : inner ℝ (K (T u)) (K v) = c * inner ℝ (J u) (J w) := by
    calc
      _ = inner ℝ (K (T u)) (K (P v)) :=
        scalar_pairing_of_decomposition K (T u) (P v) (Q v) v (hdecomp v) (hzs u v)
      _ = inner ℝ (K (T u)) (K (T w)) := congrArg (fun z => inner ℝ (K (T u)) (K z)) hw.symm
      _ = _ := hs u w
  calc
    _ = energy K (T u) (P v) := energy_of_decomposition K (T u) (P v) (Q v) v (hdecomp v) (hze u v)
    _ = energy K (T u) (T w) := congrArg (energy K (T u)) hw.symm
    _ = c * energy J u w := he u w
    _ = c * (ν * inner ℝ (J u) (J w)) := congrArg (fun r => c * r) (hu.2 w)
    _ = ν * (c * inner ℝ (J u) (J w)) := by ring
    _ = _ := congrArg (fun r => ν * r) hscalar.symm

end HotSpots.Variational

namespace HotSpots.WeakForm

variable {V E H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (J : V → H) (K : E → F) (T : V → E) (a : V → V → ℝ) (b : E → E → ℝ)
  (c : ℝ) (hc : c ≠ 0)
  (hs : ∀ u v, inner ℝ (K (T u)) (K (T v)) = c * inner ℝ (J u) (J v))
  (he : ∀ u v, b (T u) (T v) = c * a u v)

include hc hs he in
theorem eigen_restrict {ν : ℝ} {u : V}
    (hu : K (T u) ≠ 0 ∧ ∀ v, b (T u) v = ν * inner ℝ (K (T u)) (K v)) :
    J u ≠ 0 ∧ ∀ v, a u v = ν * inner ℝ (J u) (J v) := by
  refine ⟨(Variational.nonzero_iff_of_inner_scaling c hc (K (T u)) (J u) (hs u u)).mp hu.1, ?_⟩
  intro v
  apply mul_left_cancel₀ hc
  calc
    _ = b (T u) (T v) := (he u v).symm
    _ = ν * inner ℝ (K (T u)) (K (T v)) := hu.2 (T v)
    _ = ν * (c * inner ℝ (J u) (J v)) := congrArg (fun r => ν * r) (hs u v)
    _ = _ := by ring

include hc hs he in
theorem eigen_extend (P : E → E) (honto : ∀ v, ∃ w, T w = P v)
    (hps : ∀ u v, inner ℝ (K (T u)) (K v) = inner ℝ (K (T u)) (K (P v)))
    (hpe : ∀ u v, b (T u) v = b (T u) (P v))
    {ν : ℝ} {u : V} (hu : J u ≠ 0 ∧ ∀ v, a u v = ν * inner ℝ (J u) (J v)) :
    K (T u) ≠ 0 ∧ ∀ v, b (T u) v = ν * inner ℝ (K (T u)) (K v) := by
  refine ⟨(Variational.nonzero_iff_of_inner_scaling c hc (K (T u)) (J u) (hs u u)).mpr hu.1, ?_⟩
  intro v
  obtain ⟨w, hw⟩ := honto v
  calc
    _ = b (T u) (P v) := hpe u v
    _ = b (T u) (T w) := congrArg (b (T u)) hw.symm
    _ = c * a u w := he u w
    _ = c * (ν * inner ℝ (J u) (J w)) := congrArg (fun r => c * r) (hu.2 w)
    _ = ν * (c * inner ℝ (J u) (J w)) := by ring
    _ = ν * inner ℝ (K (T u)) (K (T w)) := congrArg (fun r => ν * r) (hs u w).symm
    _ = ν * inner ℝ (K (T u)) (K (P v)) := congrArg (fun z => ν * inner ℝ (K (T u)) (K z)) hw
    _ = _ := congrArg (fun r => ν * r) (hps u v).symm

end HotSpots.WeakForm
