import HotSpots.Core.SpectralGap.CoreMixedSequence

/-! The comparison and exponential eigenvalue error for the actual core cutoff family. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff

namespace HotSpots.CoreMixed

def parameterFamily (ψ : ℝ → ℝ) (β b : ℝ) : (n : ℕ) → Space n → ℝ :=
  fun _ => CoreParameter.parameter ψ β GaussianStatistics.baselineExcess b

theorem parameterFamily_measurable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β b : ℝ) (n : ℕ) :
    AEMeasurable (parameterFamily ψ β b n) (volume.restrict (ball (0 : Space n) (2 * Real.sqrt n))) :=
  (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous.aemeasurable

theorem parameterFamily_range (ψ : ℝ → ℝ) (β : ℝ) {b : ℝ} (hb : 2 ≤ b) (n : ℕ) (y : Space n) :
    parameterFamily ψ β b n y ∈ Icc 2 b :=
  CoreParameter.mem_Icc ψ β GaussianStatistics.baselineExcess hb y

theorem parameterFamily_mass (ψ : ℝ → ℝ) (β b : ℝ) {n : ℕ} (hn : 0 < n) :
    sequenceMass (parameterFamily ψ β b) n = CoreMass.exceptionalMass ψ β b n := by
  rw [sequenceMass, dif_pos hn]
  exact (CoreMass.exceptionalMass_eq ψ β b hn).symm

variable {D b : ℝ} (hD : 0 ≤ D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ)

def coreValue : ℕ → ℝ :=
  sequenceValue hD (parameterFamily ψ β b)
    (fun n _ => parameterFamily_measurable hψ β b n)
    (fun n _ y _ => parameterFamily_range ψ β hb n y)

theorem core_comparison {n : ℕ} (hn : 0 < n) (hp : CoreMass.exceptionalMass ψ β b n < 1) :
    baselineSequence D n ≤ coreValue hD hψ hb β n ∧
      coreValue hD hψ hb β n ≤ baselineSequence D n / (1 - CoreMass.exceptionalMass ψ β b n) := by
  have hp' : sequenceMass (parameterFamily ψ β b) n < 1 :=
    (parameterFamily_mass ψ β b hn).trans_lt hp
  have h := sequence_comparison hD (parameterFamily ψ β b)
    (fun n _ => parameterFamily_measurable hψ β b n)
    (fun n _ y _ => parameterFamily_range ψ β hb n y) hn hp'
  simpa only [coreValue, parameterFamily_mass ψ β b hn] using h

theorem core_asymptotics (hcompact : HasCompactSupport ψ) (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n in atTop,
      0 ≤ coreValue hD hψ hb β n - baselineSequence D n ∧
        coreValue hD hψ hb β n - baselineSequence D n ≤ C * Real.exp (-c * n)) ∧
      Tendsto (coreValue hD hψ hb β) atTop (𝓝 IntervalBaseline.eigenvalue) := by
  obtain ⟨C, c, hC, hc, hp, _, _⟩ := CoreMass.exists_constants hψ.continuous hcompact hβ hneg b
  have hs := sequence_asymptotics hD (parameterFamily ψ β b)
    (fun n _ => parameterFamily_measurable hψ β b n)
    (fun n _ y _ => parameterFamily_range ψ β hb n y) hC hc
    (fun n hn => (parameterFamily_mass ψ β b hn).trans_le (hp n hn))
  obtain ⟨C', hC', herror⟩ := hs.1
  exact ⟨⟨C', c, hC', hc, herror⟩, hs.2⟩

end HotSpots.CoreMixed
