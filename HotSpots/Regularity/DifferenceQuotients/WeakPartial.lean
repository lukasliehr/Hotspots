import HotSpots.Sobolev.WeakGradient.DomainSobolev

/-! A single distributional L2 directional derivative, with all compact tests. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)}

/-- The direction is fixed; no derivatives in the other directions are assumed. -/
def HasWeakPartial (D : Set (Space d)) (v : Space d) (f g : Space d → ℝ) : Prop :=
  MemLp f 2 (volume.restrict D) ∧ MemLp g 2 (volume.restrict D) ∧
    ∀ φ : Sobolev.Test D,
      (∫ x in D, f x * fderiv ℝ φ x v) = -(∫ x in D, g x * φ x)

namespace HasWeakPartial
variable {v : Space d} {f g F G : Space d → ℝ}

theorem congr (h : HasWeakPartial D v f g)
    (hf : f =ᵐ[volume.restrict D] F) (hg : g =ᵐ[volume.restrict D] G) :
    HasWeakPartial D v F G := by
  refine ⟨h.1.ae_eq hf, h.2.1.ae_eq hg, fun φ => ?_⟩
  convert h.2.2 φ using 1
  · apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]

theorem sub (h : HasWeakPartial D v f g) (h' : HasWeakPartial D v F G) :
    HasWeakPartial D v (f - F) (g - G) := by
  refine ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, fun φ => ?_⟩
  have hφ := test_memLp (K := D) φ.smooth φ.compact
  have hdφ := test_fderiv_memLp (K := D) φ.smooth φ.compact v
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => f x * fderiv ℝ φ x v) (g := fun x => F x * fderiv ℝ φ x v)
      (h.1.integrable_mul hdφ) (h'.1.integrable_mul hdφ),
    integral_sub (f := fun x => g x * φ x) (g := fun x => G x * φ x)
      (h.2.1.integrable_mul hφ) (h'.2.1.integrable_mul hφ), h.2.2 φ, h'.2.2 φ]
  ring

theorem unique (h : HasWeakPartial D v f g) (h' : HasWeakPartial D v f G)
    (ho : IsOpen D) : g =ᵐ[volume.restrict D] G := by
  have hd := h.sub h'
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hd.2.1.locallyIntegrable (by norm_num))
  have hz : ∀ᵐ x ∂volume.restrict D, (g - G) x = 0 := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hc hs
    have hi : (∫ x in D, (g - G) x * φ x) = 0 := by
      simpa only [Pi.sub_apply, sub_self, zero_mul, integral_zero, neg_eq_zero] using
        (hd.2.2 ⟨φ, hφ, hc, hs⟩).symm
    have he : (∫ x in D, φ x * (g - G) x) = ∫ x, φ x * (g - G) x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hs hh)), zero_mul]
    simpa only [smul_eq_mul, ← he, mul_comm] using hi
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

end HasWeakPartial

theorem HasH1Gradient.weakPartial {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient D f G) (v : Space d) :
    HasWeakPartial D v f (fun x => inner ℝ (G x) v) :=
  ⟨h.1, h.2.1.inner_const v, fun φ => h.2.2 φ φ.smooth φ.compact φ.supported v⟩

end HotSpots
