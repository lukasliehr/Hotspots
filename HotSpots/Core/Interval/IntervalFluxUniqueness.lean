import HotSpots.Core.Interval.IntervalMixedForm
import HotSpots.Core.Interval.IntervalODEUniqueness

/-! Cauchy-data uniqueness for the constructed scalar and weighted-flux
representatives, via a continuous two-dimensional linear system.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.RealLine

def fluxSystem (w : ℝ → ℝ) (μ t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((w t)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-μ * w t) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem fluxSystem_apply (w : ℝ → ℝ) (μ t : ℝ) (z : ℝ × ℝ) :
    fluxSystem w μ t z = (z.2 / w t, -μ * (w t * z.1)) := by
  simp [fluxSystem, div_eq_mul_inv, mul_comm, mul_left_comm]

theorem fluxSystem_continuous {A μ : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    ContinuousOn (fluxSystem w μ) (Icc 0 A) := by
  have hfst : ContinuousOn (fun t => (w t)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc 0 A) :=
    (hw.inv₀ (fun t ht => (hp t ht).ne')).smul continuousOn_const
  have hsnd : ContinuousOn (fun t => (-μ * w t) • ContinuousLinearMap.fst ℝ ℝ ℝ) (Icc 0 A) :=
    (continuousOn_const.mul hw).smul continuousOn_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (hfst.prodMk hsnd)

namespace ClassicalFlux

variable {A μ : ℝ} {w f g F G : ℝ → ℝ}

def state (c : ClassicalFlux A μ w f g) (t : ℝ) : ℝ × ℝ := (c.value t, c.flux t)

theorem state_continuous (c : ClassicalFlux A μ w f g) : ContinuousOn c.state (Icc 0 A) :=
  c.value_contDiff.continuousOn.prodMk c.flux_contDiff.continuousOn

theorem state_hasDerivWithinAt (c : ClassicalFlux A μ w f g) (t : ℝ) (ht : t ∈ Icc 0 A) :
    HasDerivWithinAt c.state (fluxSystem w μ t (c.state t)) (Icc 0 A) t := by
  rw [fluxSystem_apply]
  exact (c.value_derivative t ht).prodMk (c.flux_derivative t ht)

theorem eq_of_initial (c : ClassicalFlux A μ w f g) (d : ClassicalFlux A μ w F G)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (h0 : c.value 0 = d.value 0) (hP0 : c.flux 0 = d.flux 0) :
    ∀ t ∈ Icc 0 A, c.value t = d.value t ∧ c.flux t = d.flux t := by
  have hi := IntervalODE.eq_of_initial (fluxSystem_continuous hw hp)
    c.state_continuous d.state_continuous c.state_hasDerivWithinAt d.state_hasDerivWithinAt
    (show c.state 0 = d.state 0 from Prod.ext h0 hP0)
  intro t ht
  exact ⟨congrArg Prod.fst (hi ht), congrArg Prod.snd (hi ht)⟩

theorem zero_of_zero_initial (c : ClassicalFlux A μ w f g)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (h0 : c.value 0 = 0) (hP0 : c.flux 0 = 0) :
    ∀ t ∈ Icc 0 A, c.value t = 0 ∧ c.flux t = 0 := by
  have hi := IntervalODE.zero_of_zero_initial (fluxSystem_continuous hw hp)
    c.state_continuous c.state_hasDerivWithinAt (show c.state 0 = 0 from Prod.ext h0 hP0)
  intro t ht
  exact ⟨congrArg Prod.fst (hi t ht), congrArg Prod.snd (hi t ht)⟩

theorem smul_of_initial (c : ClassicalFlux A μ w f g) (d : ClassicalFlux A μ w F G)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (r : ℝ) (h0 : d.value 0 = r * c.value 0) (hP0 : d.flux 0 = r * c.flux 0) :
    ∀ t ∈ Icc 0 A, d.value t = r * c.value t ∧ d.flux t = r * c.flux t := by
  have hd : ∀ t ∈ Icc 0 A, HasDerivWithinAt (fun s => r • c.state s)
      (fluxSystem w μ t (r • c.state t)) (Icc 0 A) t := by
    intro t ht
    rw [map_smul]
    exact (c.state_hasDerivWithinAt t ht).const_smul r
  have hinit : d.state 0 = r • c.state 0 := Prod.ext h0 hP0
  have hcont : ContinuousOn (fun s => r • c.state s) (Icc 0 A) :=
    c.state_continuous.const_smul r
  have hi := IntervalODE.eq_of_initial (fluxSystem_continuous hw hp) d.state_continuous
    hcont d.state_hasDerivWithinAt hd hinit
  intro t ht
  exact ⟨congrArg Prod.fst (hi ht), congrArg Prod.snd (hi ht)⟩

theorem proportional_neumann (c : ClassicalFlux A μ w f g) (d : ClassicalFlux A μ w F G)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hc : ∃ t ∈ Icc 0 A, c.value t ≠ 0) (hcP : c.flux 0 = 0) (hdP : d.flux 0 = 0) :
    ∃ r : ℝ, ∀ t ∈ Icc 0 A, d.value t = r * c.value t ∧ d.flux t = r * c.flux t := by
  have h0 : c.value 0 ≠ 0 := by
    intro h
    obtain ⟨t, ht, hne⟩ := hc
    exact hne (c.zero_of_zero_initial hw hp h hcP t ht).1
  refine ⟨d.value 0 / c.value 0, c.smul_of_initial d hw hp _ ?_ ?_⟩
  · exact (div_mul_cancel₀ _ h0).symm
  · rw [hdP, hcP, mul_zero]

theorem proportional_mixed (c : ClassicalFlux A μ w f g) (d : ClassicalFlux A μ w F G)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hc : ∃ t ∈ Icc 0 A, c.value t ≠ 0) (hc0 : c.value 0 = 0) (hd0 : d.value 0 = 0) :
    ∃ r : ℝ, ∀ t ∈ Icc 0 A, d.value t = r * c.value t ∧ d.flux t = r * c.flux t := by
  have hP : c.flux 0 ≠ 0 := by
    intro h
    obtain ⟨t, ht, hne⟩ := hc
    exact hne (c.zero_of_zero_initial hw hp hc0 h t ht).1
  refine ⟨d.flux 0 / c.flux 0, c.smul_of_initial d hw hp _ ?_ ?_⟩
  · rw [hd0, hc0, mul_zero]
  · exact (div_mul_cancel₀ _ hP).symm

end ClassicalFlux
end HotSpots.RealLine
