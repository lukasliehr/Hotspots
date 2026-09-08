import HotSpots.Foundations.GraphShearWeak
import HotSpots.Foundations.SmoothCoefficientLocalization
import HotSpots.Foundations.WeakOrderGradient

/-! Iterating the proved first weak chain rule and the finite product rule
transports every actual finite array order through the triangular chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.GraphShear
variable {n m : ℕ} {O : Set (Space (n + 1))} {γ : Space n → ℝ}

def scalar (hγ : Continuous γ) (O : Set (Space (n + 1))) :
    WeakPartial.Scalar O →ₗᵢ[ℝ] WeakPartial.Scalar (map γ ⁻¹' O) :=
  Lp.compMeasurePreservingₗᵢ ℝ (map γ) (preserving_restrict hγ O)

theorem scalar_ae (hγ : Continuous γ) (f : WeakPartial.Scalar O) :
    scalar hγ O f =ᵐ[volume.restrict (map γ ⁻¹' O)] (fun x => f (map γ x)) :=
  Lp.coeFn_compMeasurePreserving f (preserving_restrict hγ O)

theorem scalar_norm (hγ : Continuous γ) (f : WeakPartial.Scalar O) : ‖scalar hγ O f‖ = ‖f‖ :=
  (scalar hγ O).norm_map f

theorem hasOrder_scalar (hγ : ContDiff ℝ ∞ γ) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    {f : WeakPartial.Scalar O} (hf : WeakArray.HasOrder O m f) :
    WeakArray.HasOrder (map γ ⁻¹' O) m (scalar hγ.continuous O f) := by
  have hs : IsOpen (map γ ⁻¹' O) := ho.preimage (homeomorph hγ.continuous).continuous
  have hbs : Bornology.IsBounded (map γ ⁻¹' O) :=
    VolumePullback.preimage_bounded (homeomorph hγ.continuous) hb
  induction m generalizing f with
  | zero => exact WeakArray.hasOrder_zero _
  | succ m ih =>
    obtain ⟨G, g, hw, hg, hcoord⟩ := WeakArray.exists_gradient ho hf
    have hc (a : Fin (n + 1)) :
        (fun x => inner ℝ (G (map γ x)) (EuclideanSpace.single a 1)) =ᵐ[volume.restrict (map γ ⁻¹' O)]
          (scalar hγ.continuous O (g a)) := by
      exact ((preserving_restrict hγ.continuous O).quasiMeasurePreserving.ae_eq (hcoord a)).trans
        (scalar_ae hγ.continuous (g a)).symm
    apply (WeakArray.hasOrder_succ_iff hs _).mpr
    intro a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · exact ⟨scalar hγ.continuous O (g (Fin.last n)),
        (weak_normal hγ ho hb hw).congr (scalar_ae hγ.continuous f).symm (hc (Fin.last n)),
        ih (hg (Fin.last n))⟩
    · obtain ⟨ζ, hζ⟩ := SmoothCutoff.exists_coefficient hbs (coefficient_smooth hγ j)
      let q := SmoothCutoff.multiply (map γ ⁻¹' O) ζ (scalar hγ.continuous O (g (Fin.last n)))
      refine ⟨scalar hγ.continuous O (g j.castSucc) + q, ?_,
        WeakArray.hasOrder_add hs (ih (hg j.castSucc))
          (SmoothCutoff.hasOrder_multiply hs ζ _ (ih (hg (Fin.last n))))⟩
      apply (weak_tangent hγ ho hb hw j).congr (scalar_ae hγ.continuous f).symm
      filter_upwards [hc j.castSucc, hc (Fin.last n),
        SmoothCutoff.multiply_ae ζ (scalar hγ.continuous O (g (Fin.last n))),
        Lp.coeFn_add (scalar hγ.continuous O (g j.castSucc)) q, ae_restrict_mem hs.measurableSet]
        with x ha hn hq hadd hx
      change _ = (scalar hγ.continuous O (g j.castSucc) + q) x
      rw [hadd]
      change _ = scalar hγ.continuous O (g j.castSucc) x + q x
      rw [ha, hn]
      change _ = scalar hγ.continuous O (g j.castSucc) x +
        SmoothCutoff.multiply (map γ ⁻¹' O) ζ (scalar hγ.continuous O (g (Fin.last n))) x
      rw [hq, hζ x hx]

end HotSpots.GraphShear
