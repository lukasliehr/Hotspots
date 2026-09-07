import HotSpots.Definitions

/-!
# The exact distributional gradient

Compact-test integrability and uniqueness for `HasH1Gradient`. These facts use
the original unrestricted ambient representatives and restricted volume.
Blueprint: `lem:weak-test-functionals`, `lem:weak-gradient-unique`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)}

theorem test_memLp {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : MemLp φ 2 (volume.restrict K) :=
  hφ.continuous.memLp_of_hasCompactSupport hc

theorem test_fderiv_memLp {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Space d) :
    MemLp (fun x => (fderiv ℝ φ x) v) 2 (volume.restrict K) := by
  apply Continuous.memLp_of_hasCompactSupport _ (hc.fderiv_apply ℝ v)
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

namespace HasH1Gradient

variable {f g : Space d → ℝ} {G H : Space d → Space d}

theorem congr (hf : HasH1Gradient K f G)
    (hfg : f =ᵐ[volume.restrict K] g) (hGH : G =ᵐ[volume.restrict K] H) :
    HasH1Gradient K g H := by
  refine ⟨hf.1.ae_eq hfg, hf.2.1.ae_eq hGH, ?_⟩
  intro φ hφ hc hs v
  convert hf.2.2 φ hφ hc hs v using 1
  · apply integral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hGH] with x hx
    rw [hx]

theorem zero (K : Set (Space d)) :
    HasH1Gradient K (fun _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  intro φ hφ hc hs v
  simp

/-- Restrict a weak pair to an arbitrary smaller domain, keeping all its compact tests. -/
theorem restrict (hf : HasH1Gradient K f G) {U : Set (Space d)} (hUK : U ⊆ K) :
    HasH1Gradient U f G := by
  refine ⟨hf.1.mono_measure (Measure.restrict_mono hUK le_rfl),
    hf.2.1.mono_measure (Measure.restrict_mono hUK le_rfl), ?_⟩
  intro φ hφ hcompact hs v
  have hleft (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, f x * (fderiv ℝ φ x) v) = ∫ x, f x * (fderiv ℝ φ x) v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hS h))]
    simp
  have hright (S : Set (Space d)) (hS : tsupport φ ⊆ S) :
      (∫ x in S, inner ℝ (G x) v * φ x) = ∫ x, inner ℝ (G x) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), mul_zero]
  rw [hleft U hs, hright U hs, ← hleft K (hs.trans hUK), ← hright K (hs.trans hUK)]
  exact hf.2.2 φ hφ hcompact (hs.trans hUK) v

theorem add (hf : HasH1Gradient K f G) (hg : HasH1Gradient K g H) :
    HasH1Gradient K (f + g) (G + H) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  intro φ hφ hc hs v
  have hφ₂ : MemLp φ 2 (volume.restrict K) := test_memLp hφ hc
  have hdφ := test_fderiv_memLp (K := K) hφ hc v
  simp only [Pi.add_apply, add_mul, inner_add_left]
  rw [integral_add (f := fun x => f x * (fderiv ℝ φ x) v)
      (g := fun x => g x * (fderiv ℝ φ x) v)
      (hf.1.integrable_mul hdφ) (hg.1.integrable_mul hdφ),
    integral_add (f := fun x => inner ℝ (G x) v * φ x)
      (g := fun x => inner ℝ (H x) v * φ x)
      ((hf.2.1.inner_const v).integrable_mul hφ₂)
      ((hg.2.1.inner_const v).integrable_mul hφ₂),
    hf.2.2 φ hφ hc hs v, hg.2.2 φ hφ hc hs v]
  ring

theorem smul (hf : HasH1Gradient K f G) (c : ℝ) :
    HasH1Gradient K (c • f) (c • G) := by
  refine ⟨hf.1.const_smul c, hf.2.1.const_smul c, ?_⟩
  intro φ hφ hc hs v
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc,
    integral_const_mul, hf.2.2 φ hφ hc hs v]
  ring

theorem neg (hf : HasH1Gradient K f G) : HasH1Gradient K (-f) (-G) := by
  simpa using hf.smul (-1)

theorem sub (hf : HasH1Gradient K f G) (hg : HasH1Gradient K g H) :
    HasH1Gradient K (f - g) (G - H) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Weak gradients are unique on any open set, including unbounded ones. -/
theorem unique (hf : HasH1Gradient K f G) (hh : HasH1Gradient K f H)
    (hK : IsOpen K) : G =ᵐ[volume.restrict K] H := by
  have hdiff := hf.sub hh
  have hcoord (i : Fin d) :
      ∀ᵐ x ∂(volume.restrict K),
        inner ℝ ((G - H) x) (EuclideanSpace.single i 1) = 0 := by
    let v : Space d := EuclideanSpace.single i 1
    have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hdiff.2.1.inner_const (𝕜 := ℝ) v).locallyIntegrable (by norm_num))
    apply (ae_restrict_iff' hK.measurableSet).mpr
    apply hK.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hc hs
    have hi : (∫ x in K, inner ℝ ((G - H) x) v * φ x) = 0 := by
      simpa only [Pi.sub_apply, sub_self, zero_mul, integral_zero, neg_eq_zero]
        using (hdiff.2.2 φ hφ hc hs v).symm
    have hext : (∫ x in K, φ x * inner ℝ ((G - H) x) v) =
        ∫ x, φ x * inner ℝ ((G - H) x) v := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hs h))
      rw [hz, zero_mul]
    simpa only [smul_eq_mul, ← hext, mul_comm] using hi
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext i
  have hi := hx i
  simpa [EuclideanSpace.inner_single_right, sub_eq_zero] using hi

end HasH1Gradient
end HotSpots
