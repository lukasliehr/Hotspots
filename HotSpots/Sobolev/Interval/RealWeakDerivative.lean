import HotSpots.Sobolev.Interval.RealLine

/-! Real interval notation for the original weak-gradient definition, with
both directions of the Euclidean coordinate bridge proved.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

def HasWeakDerivative (K : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict K) ∧ MemLp g 2 (volume.restrict K) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      (∫ t in K, f t * deriv φ t) = -(∫ t in K, g t * φ t)

theorem weakDerivative_iff_gradient {K : Set ℝ} {f g : ℝ → ℝ} :
    HasWeakDerivative K f g ↔
      HasH1Gradient (coordinate ⁻¹' K) (f ∘ coordinate) (point ∘ g ∘ coordinate) := by
  constructor
  · rintro ⟨hf, hg, hweak⟩
    refine ⟨memLp_coordinate.mpr hf, memLp_point.mpr (memLp_coordinate.mpr hg), ?_⟩
    intro φ hφ hc hs v
    let ψ : ℝ → ℝ := φ ∘ point
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp point.contDiff
    have hψc : HasCompactSupport ψ := hc.comp_homeomorph point.toHomeomorph
    have hψs : tsupport ψ ⊆ K := by
      intro t ht
      have ht' : point t ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ point.continuous ht
      simpa only [mem_preimage, coordinate_point] using hs ht'
    have hd (x : Space 1) : fderiv ℝ φ x v = deriv ψ (coordinate x) * coordinate v := by
      have heq : ψ ∘ coordinate = φ := by
        funext y; simp only [ψ, Function.comp_apply, point_coordinate]
      rw [← derivative_coordinate (hψ.differentiable (by simp)) x v, heq]
    have heq (x : Space 1) : φ x = ψ (coordinate x) := by
      simp only [ψ, Function.comp_apply, point_coordinate]
    simp only [Function.comp_apply, hd, inner_eq, coordinate_point]
    simp_rw [heq, ← mul_assoc, mul_right_comm (g (coordinate _)) (coordinate v)]
    rw [integral_mul_const, integral_mul_const]
    rw [integral_coordinate K (fun t => f t * deriv ψ t),
      integral_coordinate K (fun t => g t * ψ t), hweak ψ hψ hψc hψs]
    ring
  · intro h
    refine ⟨memLp_coordinate.mp h.1, memLp_coordinate.mp (memLp_point.mp h.2.1), ?_⟩
    intro φ hφ hc hs
    have hφc : HasCompactSupport (φ ∘ coordinate) := hc.comp_homeomorph coordinate.toHomeomorph
    have hφs : tsupport (φ ∘ coordinate) ⊆ coordinate ⁻¹' K :=
      (tsupport_comp_subset_preimage φ coordinate.continuous).trans (preimage_mono hs)
    have hi := h.2.2 (φ ∘ coordinate) (hφ.comp coordinate.contDiff) hφc hφs (point 1)
    simp only [Function.comp_apply, derivative_coordinate (hφ.differentiable (by simp)),
      inner_eq, coordinate_point, mul_one] at hi
    rwa [integral_coordinate K (fun t => f t * deriv φ t),
      integral_coordinate K (fun t => g t * φ t)] at hi

namespace HasWeakDerivative

variable {K : Set ℝ} {f g F G : ℝ → ℝ}

theorem congr (h : HasWeakDerivative K f g)
    (hf : f =ᵐ[volume.restrict K] F) (hg : g =ᵐ[volume.restrict K] G) :
    HasWeakDerivative K F G := by
  apply weakDerivative_iff_gradient.mpr
  apply (weakDerivative_iff_gradient.mp h).congr
  · exact ae_coordinate.mpr hf
  · filter_upwards [ae_coordinate.mpr hg] with x hx
    exact congrArg point hx

theorem sub (h : HasWeakDerivative K f g) (h' : HasWeakDerivative K F G) :
    HasWeakDerivative K (f - F) (g - G) := by
  apply weakDerivative_iff_gradient.mpr
  have hh := (weakDerivative_iff_gradient.mp h).sub (weakDerivative_iff_gradient.mp h')
  change HasH1Gradient _ (fun x => f (coordinate x) - F (coordinate x))
    (fun x => point (g (coordinate x)) - point (G (coordinate x))) at hh
  simpa only [Function.comp_def, Pi.sub_apply, map_sub] using hh

theorem eq_const_of_zero (h : HasWeakDerivative K f (fun _ => 0))
    (hK : IsOpen K) (hc : IsPreconnected K) :
    ∃ c : ℝ, f =ᵐ[volume.restrict K] (fun _ => c) := by
  have hgrad : HasH1Gradient (coordinate ⁻¹' K) (f ∘ coordinate) (fun _ => 0) := by
    simpa only [Function.comp_def, map_zero] using weakDerivative_iff_gradient.mp h
  have hpre : IsPreconnected (coordinate ⁻¹' K) := by
    have heq : coordinate ⁻¹' K = point '' K := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · intro hx; exact ⟨coordinate x, hx, point_coordinate x⟩
      · rintro ⟨t, ht, rfl⟩; simpa only [coordinate_point] using ht
    rw [heq]
    exact hc.image point point.continuous.continuousOn
  obtain ⟨c, hc'⟩ := hgrad.eq_const_of_zero (hK.preimage coordinate.continuous) hpre
  exact ⟨c, ae_coordinate.mp hc'⟩

end HasWeakDerivative
end HotSpots.RealLine
