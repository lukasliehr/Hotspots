import HotSpots.Wings.Transport.CompactLipschitzFamily

/-! Turn classification of every convergent subsequence into existence and
uniform convergence of an ambient representative of the unique profile. -/

noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace HotSpots.CompactLipschitzFamily

def ambient {X : Type*} [PseudoMetricSpace X] (D : Set X) (f : D →ᵇ ℝ) (x : X) : ℝ :=
  by
    classical
    exact if hx : x ∈ D then f ⟨x, hx⟩ else 0

@[simp] theorem ambient_coe {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (f : D →ᵇ ℝ) (x : D) : ambient D f x = f x := by
  simp only [ambient, dif_pos x.property]

theorem uniform_ambient_of_tendsto {X I : Type*} [PseudoMetricSpace X]
    {D : Set X} {l : Filter I} {f : I → X → ℝ} {g : I → (D →ᵇ ℝ)} {h : D →ᵇ ℝ}
    (heq : ∀ᶠ i in l, ∀ x : D, g i x = f i x)
    (hlim : Tendsto g l (𝓝 h)) :
    TendstoUniformlyOn f (ambient D h) l D := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [heq, Metric.tendsto_nhds.mp hlim ε hε] with i hi hdist
  intro x hx
  have hbound := BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : D)
    (f := h) (g := g i)
  rw [hi ⟨x, hx⟩] at hbound
  have ha : ambient D h x = h ⟨x, hx⟩ := by simp only [ambient, dif_pos hx]
  rw [ha]
  exact hbound.trans_lt (by simpa only [dist_comm] using hdist)

theorem exists_uniform_limit_of_unique_profile
    {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f : ℝ → X → ℝ} {g : ℝ → (D →ᵇ ℝ)} {K : Set (D →ᵇ ℝ)}
    (hK : IsCompact K) (hg : ∀ᶠ ell : ℝ in atTop, g ell ∈ K)
    (heq : ∀ᶠ ell : ℝ in atTop, ∀ x : D, g ell x = f ell x)
    (P : (X → ℝ) → Prop)
    (hclass : ∀ (ell : ℕ → ℝ), Tendsto ell atTop atTop →
      ∀ phi : X → ℝ, TendstoUniformlyOn (fun j => f (ell j)) phi atTop D → P phi)
    (hunique : ∀ phi psi, P phi → P psi → EqOn phi psi D) :
    ∃ phi : X → ℝ, P phi ∧ TendstoUniformlyOn f phi atTop D := by
  have hNat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨h, hhK, s, hs, hlim⟩ := hK.tendsto_subseq' (hNat.eventually hg).frequently
  have hEll : Tendsto (fun j => (s j : ℝ)) atTop atTop := hNat.comp hs.tendsto_atTop
  have hraw : TendstoUniformlyOn (fun j => f (s j : ℝ)) (ambient D h) atTop D := by
    apply uniform_ambient_of_tendsto (hEll.eventually heq)
    simpa only [Function.comp_def] using hlim
  have hP : P (ambient D h) := hclass _ hEll _ hraw
  refine ⟨ambient D h, hP, uniform_ambient_of_tendsto heq ?_⟩
  apply tendsto_atTop_of_eventually_compact_of_unique_seq hK hg
  intro ell hEll h' _hh' hlim'
  have hP' : P (ambient D h') := hclass ell hEll _
    (uniform_ambient_of_tendsto (hEll.eventually heq) hlim')
  apply BoundedContinuousFunction.ext
  intro x
  have hsame := hunique (ambient D h') (ambient D h) hP' hP x.property
  simpa only [ambient_coe] using hsame

end HotSpots.CompactLipschitzFamily
