import HotSpots.Heat.Semigroup.FormHeat

/-! A bounded map transporting the basis eigenvectors transports the full
heat operator, by convergence of the actual Hilbert expansions. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology NNReal
namespace HotSpots.Spectral
variable {ι H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem heat_intertwining (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (T : H →L[ℝ] K) (S : K →L[ℝ] K) (t : ℝ≥0)
    (hb : ∀ i, S (T (b i)) = heatFactor (lam i) t • T (b i)) (f : H) :
    T (heat b lam hlam t f) = S (T f) := by
  have h1 := (heat_hasSum b lam hlam t f).map T.toAddMonoidHom T.continuous
  have h2 := (b.hasSum_repr f).map (S.comp T).toAddMonoidHom (S.comp T).continuous
  change HasSum (fun i => T ((heatFactor (lam i) t * inner ℝ f (b i)) • b i))
    (T (heat b lam hlam t f)) at h1
  change HasSum (fun i => S (T ((b.repr f i) • b i))) (S (T f)) at h2
  have hsum : HasSum (fun i => (heatFactor (lam i) t * inner ℝ f (b i)) • T (b i))
      (S (T f)) := by
    simp only [map_smul, hb, smul_smul, b.repr_apply_apply] at h2
    have he (i : ι) : inner ℝ (b i) f * heatFactor (lam i) t =
        heatFactor (lam i) t * inner ℝ f (b i) := by rw [real_inner_comm (b i) f]; ring
    simpa only [he] using h2
  exact (by simpa only [map_smul] using h1 :
    HasSum (fun i => (heatFactor (lam i) t * inner ℝ f (b i)) • T (b i))
      (T (heat b lam hlam t f))).unique hsum

end HotSpots.Spectral
