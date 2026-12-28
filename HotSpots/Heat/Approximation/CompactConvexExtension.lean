import HotSpots.Heat.Approximation.CompactLipschitzExtension

/-! Convexity and symmetry of the attained infimum extension. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace HotSpots.CompactExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) {v : E → ℝ} {L : ℝ≥0}
  (hv : LipschitzOnWith L v K)

theorem extension_convex (hconv : ConvexOn ℝ K v) : ConvexOn ℝ univ (extension hc hn hv) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ s t hs ht hst
  let a := minimizer hc hn hv z
  let b := minimizer hc hn hv w
  have ha : a ∈ K := minimizer_mem hc hn hv z
  have hb : b ∈ K := minimizer_mem hc hn hv w
  have hcomb := hconv.1 ha hb hs ht hst
  have he : s • z + t • w - (s • a + t • b) = s • (z - a) + t • (w - b) := by
    simp only [smul_sub]
    abel
  have hnorm : ‖s • z + t • w - (s • a + t • b)‖ ≤ s * ‖z - a‖ + t * ‖w - b‖ := by
    rw [he]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht] using
      norm_add_le (s • (z - a)) (t • (w - b))
  calc
    _ ≤ v (s • a + t • b) + L * ‖s • z + t • w - (s • a + t • b)‖ :=
      extension_le hc hn hv _ hcomb
    _ ≤ (s • v a + t • v b) + L * (s * ‖z - a‖ + t * ‖w - b‖) :=
      add_le_add (hconv.2 ha hb hs ht hst) (mul_le_mul_of_nonneg_left hnorm L.coe_nonneg)
    _ = _ := by simp only [smul_eq_mul, extension, a, b]; ring

theorem extension_isometry_le (S : E →ₗᵢ[ℝ] E) (hK : MapsTo S K K)
    (hsym : ∀ a ∈ K, v (S a) = v a) (z : E) :
    extension hc hn hv (S z) ≤ extension hc hn hv z := by
  have h := extension_le hc hn hv (S z) (hK (minimizer_mem hc hn hv z))
  rw [hsym _ (minimizer_mem hc hn hv z), ← map_sub, S.norm_map] at h
  exact h

theorem extension_reflection (S : E →ₗᵢ[ℝ] E) (hS : Function.Involutive S) (hK : MapsTo S K K)
    (hsym : ∀ a ∈ K, v (S a) = v a) (z : E) :
    extension hc hn hv (S z) = extension hc hn hv z := by
  apply le_antisymm (extension_isometry_le hc hn hv S hK hsym z)
  have h := extension_isometry_le hc hn hv S hK hsym (S z)
  rwa [hS z] at h

end HotSpots.CompactExtension
