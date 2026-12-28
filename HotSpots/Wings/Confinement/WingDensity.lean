import HotSpots.Wings.Confinement.GaussianWingTail
import HotSpots.Wings.Confinement.CompactPositiveWeight
import HotSpots.Sobolev.Cylinder.SlabMeasureSplit

/-! Actual wing and core densities, finite normalizers, and bounded positive weights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric
open scoped NNReal

namespace HotSpots.Wing

variable {n : ℕ}

theorem domain_open (n : ℕ) (m : ℝ) : IsOpen (domain n m) := Cylinder.slab_open isOpen_ball

theorem domain_bounded (n : ℕ) (m : ℝ) : Bornology.IsBounded (domain n m) := Cylinder.slab_bounded isBounded_ball

theorem domain_nonempty {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) : (domain n m).Nonempty :=
  Cylinder.slab_nonempty (by linarith [length_pos hm]) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))

theorem core_subset_domain {m : ℝ} (hm : 0 < m) : CorePotential.core n ⊆ domain n m := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1, length_pos hm], by linarith [hz.1.2, length_pos hm]⟩, hz.2⟩

instance domain_finite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) :=
  CoreParity.slab_ball_finite n (-4 - length m) (4 + length m) (2 * Real.sqrt n)

def density (E : Space (n + 1) → ℝ) (c m ell : ℝ) (z : Space (n + 1)) : ℝ :=
  Real.exp (-potential E c m ell z)

def coreDensity (E : Space (n + 1) → ℝ) (z : Space (n + 1)) : ℝ := Real.exp (-E z)

def normalization (E : Space (n + 1) → ℝ) (c m ell : ℝ) : ℝ := ∫ z in domain n m, density E c m ell z

def coreNormalization (E : Space (n + 1) → ℝ) : ℝ := ∫ z in CorePotential.core n, coreDensity E z

theorem density_pos (E : Space (n + 1) → ℝ) (c m ell : ℝ) (z : Space (n + 1)) :
    0 < density E c m ell z := Real.exp_pos _

theorem coreDensity_integrable {E : Space (n + 1) → ℝ} (hE : Continuous E) :
    IntegrableOn (coreDensity E) (CorePotential.core n) :=
  (((Real.continuous_exp.comp hE.neg).continuousOn).integrableOn_compact
    (Cylinder.slab_bounded isBounded_ball).isCompact_closure).mono_set subset_closure

theorem coreNormalization_pos {n : ℕ} (hn : 0 < n) {E : Space (n + 1) → ℝ} (hE : Continuous E) :
    0 < coreNormalization E := by
  let : NeZero (volume.restrict (CorePotential.core n)) := ⟨CoreParity.full_volume_ne_zero hn⟩
  exact integral_exp_pos (coreDensity_integrable hE)

theorem density_core {E : Space (n + 1) → ℝ} (c m ell : ℝ) {z : Space (n + 1)}
    (hz : z ∈ closure (CorePotential.core n)) (hE : 0 ≤ E z) :
    density E c m ell z = coreDensity E z := by
  rw [density, potential_core c m ell hz hE]
  rfl

variable {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

include hc hm hM hn hE in
theorem density_continuousOn_closure (ell : ℝ) : ContinuousOn (density E c m ell) (closure (domain n m)) := by
  obtain ⟨J, hJ⟩ := potential_lipschitzOn hc hm hM hE ell
  exact (Real.continuous_exp.comp_continuousOn hJ.continuousOn.neg).mono (closure_domain_subset_neighborhood hn m)

include hc hm hM hn hE in
theorem density_integrable (ell : ℝ) : IntegrableOn (density E c m ell) (domain n m) :=
  ((density_continuousOn_closure hc hm hM hn hE ell).integrableOn_compact
    (domain_bounded n m).isCompact_closure).mono_set subset_closure

def weight (ell : ℝ) : WeightedSobolev.Weight (domain n m) :=
  WeightedSobolev.compactPositiveWeight (domain_open n m).measurableSet (domain_bounded n m).isCompact_closure
    (domain_nonempty hn hm) (density E c m ell) (density_continuousOn_closure hc hm hM hn hE ell)
    (fun z _ => density_pos E c m ell z)

theorem weight_density (ell : ℝ) :
    (fun z => ((weight hc hm hM hn hE ell).density z : ℝ)) =ᵐ[volume.restrict (domain n m)] density E c m ell :=
  WeightedSobolev.compactPositiveWeight_density _ _ _ _ _ _

include hc hm hM hn hE in
theorem normalization_pos (ell : ℝ) : 0 < normalization E c m ell := by
  let : NeZero (volume.restrict (domain n m)) :=
    ⟨open_domain_measure_ne_zero (domain_open n m) (domain_nonempty hn hm)⟩
  exact integral_exp_pos (density_integrable hc hm hM hn hE ell)

end HotSpots.Wing
