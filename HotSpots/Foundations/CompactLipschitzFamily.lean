import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Compactness and unique-cluster convergence for uniformly bounded,
equi-Lipschitz families on a compact metric space. -/

noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace HotSpots.CompactLipschitzFamily

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Norm convergence of bounded continuous functions is uniform convergence
of their values on the whole source. -/
theorem tendstoUniformly_coe_of_tendsto
    {I : Type*} {l : Filter I} {f : I → (X →ᵇ ℝ)} {g : X →ᵇ ℝ}
    (h : Tendsto f l (𝓝 g)) :
    TendstoUniformlyOn (fun i x => f i x) g l univ := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h ε hε)] with i hi
  intro x _hx
  calc
    dist (g x) (f i x) ≤ dist g (f i) :=
      BoundedContinuousFunction.dist_coe_le_dist x
    _ = dist (f i) g := dist_comm _ _
    _ < ε := hi

/-- A common pointwise bound and Lipschitz constant give compact closure in
the uniform topology. -/
theorem compact_closure (S L : ℝ≥0) :
    IsCompact (closure {f : X →ᵇ ℝ |
      (∀ x, f x ∈ Icc (-(S : ℝ)) (S : ℝ)) ∧ LipschitzWith L f}) := by
  apply BoundedContinuousFunction.arzela_ascoli
    (Icc (-(S : ℝ)) (S : ℝ)) isCompact_Icc
  · intro f x hf
    exact hf.1 x
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous
    intro f
    exact f.property.2

/-- An eventually uniformly bounded, equi-Lipschitz family converges once
every cluster point in its Arzelà--Ascoli compact closure is identified. -/
theorem tendsto_of_unique_cluster
    {I : Type*} {l : Filter I} {S L : ℝ≥0}
    {f : I → (X →ᵇ ℝ)} {g : X →ᵇ ℝ}
    (hf : ∀ᶠ i in l,
      (∀ x, f i x ∈ Icc (-(S : ℝ)) (S : ℝ)) ∧ LipschitzWith L (f i))
    (hunique : ∀ h ∈ closure {u : X →ᵇ ℝ |
        (∀ x, u x ∈ Icc (-(S : ℝ)) (S : ℝ)) ∧ LipschitzWith L u},
      MapClusterPt h l f → h = g) :
    Tendsto f l (𝓝 g) := by
  apply (compact_closure S L).tendsto_nhds_of_unique_mapClusterPt
  · exact hf.mono fun i hi => subset_closure hi
  · exact hunique

/-- For a real-indexed family, eventual containment in a compact set reduces
full convergence at infinity to identification of every convergent sequence
whose parameters tend to infinity.  This is the form needed when the limit
equation is available for sequences. -/
theorem tendsto_atTop_of_eventually_compact_of_unique_seq
    {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y} {g : Y} {K : Set Y}
    (hK : IsCompact K) (hf : ∀ᶠ ell : ℝ in atTop, f ell ∈ K)
    (hunique : ∀ (ell : ℕ → ℝ) (hEll : Tendsto ell atTop atTop)
      (h : Y), h ∈ K → Tendsto (fun j => f (ell j)) atTop (𝓝 h) → h = g) :
    Tendsto f atTop (𝓝 g) := by
  apply tendsto_of_subseq_tendsto
  intro ell hEll
  have hfrequent : ∃ᶠ j : ℕ in atTop, f (ell j) ∈ K :=
    (hEll.eventually hf).frequently
  obtain ⟨h, hhK, phi, hphi, hlim⟩ := hK.tendsto_subseq' hfrequent
  have heq : h = g :=
    hunique (fun j => ell (phi j)) (hEll.comp hphi.tendsto_atTop) h hhK (by
      simpa only [Function.comp_def] using hlim)
  exact ⟨phi, by simpa only [Function.comp_def, heq] using hlim⟩

/-- An eventually continuous, unit-bounded, equi-Lipschitz family on a
compact set has representatives that eventually lie in one compact subset of
the uniform function space. -/
theorem eventually_precompact_restrictions
    {Y I : Type*} [PseudoMetricSpace Y] {D : Set Y} (hD : IsCompact D)
    {l : Filter I} {f : I → Y → ℝ} {L : ℝ≥0}
    (hgood : ∀ᶠ i in l, ContinuousOn (f i) D ∧
      LipschitzOnWith L (f i) D ∧ ∀ x ∈ D, |f i x| ≤ 1) :
    ∃ g : I → (D →ᵇ ℝ),
      (∀ᶠ i in l, ∀ x : D, g i x = f i x) ∧
      (∀ᶠ i in l, g i ∈ closure {u : D →ᵇ ℝ |
        (∀ x, u x ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith L u}) := by
  classical
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let good : I → Prop := fun i => ContinuousOn (f i) D ∧
    LipschitzOnWith L (f i) D ∧ ∀ x ∈ D, |f i x| ≤ 1
  let g : I → (D →ᵇ ℝ) := fun i =>
    if hi : good i then
      BoundedContinuousFunction.mkOfCompact
        ⟨D.domRestrict (f i), hi.1.restrict⟩
    else 0
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hgood] with i hi
    have higi : good i := by simpa only [good] using hi
    intro x
    change (if h : good i then
      BoundedContinuousFunction.mkOfCompact
        ⟨D.domRestrict (f i), h.1.restrict⟩ else 0) x = f i x
    rw [dif_pos higi]
    rfl
  · filter_upwards [hgood] with i hi
    have higi : good i := by simpa only [good] using hi
    change (if h : good i then
      BoundedContinuousFunction.mkOfCompact
        ⟨D.domRestrict (f i), h.1.restrict⟩ else 0) ∈
          closure {u : D →ᵇ ℝ |
            (∀ x, u x ∈ Icc (-1 : ℝ) 1) ∧ LipschitzWith L u}
    rw [dif_pos higi]
    apply subset_closure
    refine ⟨?_, ?_⟩
    · intro x
      exact (abs_le.mp (hi.2.2 x x.property))
    · exact hi.2.1.to_restrict

end HotSpots.CompactLipschitzFamily
