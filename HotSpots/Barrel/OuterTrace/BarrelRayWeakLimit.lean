import HotSpots.Barrel.RadialSpectrum.BarrelProfileSlab
import HotSpots.Barrel.OuterTrace.L2DominatedErrors
import HotSpots.Barrel.OuterTrace.IntervalLocalRepresentative

/-! Closure of the unaveraged ray weak-derivative identities in beta L2.
A countable positive-interval cover gives one common exceptional set. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HotSpots.Barrel

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
  {p : ℕ} [NeZero p] (hp : 0 < p) {ε : ℝ} (hε : 0 < ε)

def raySlabConstant : ℝ≥0∞ :=
  (ENNReal.ofReal ((p : ℝ) * ε ^ (p - 1)))⁻¹

include hp hε in
theorem raySlabConstant_ne_top : raySlabConstant (p := p) (ε := ε) ≠ ∞ :=
  ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast hp) (pow_pos hε _))).ne'

include hp hε in
theorem raySlab_dominated :
    (volume.restrict (Ioo ε 1)).prod ν ≤
      raySlabConstant (p := p) (ε := ε) • ((beta p).prod ν) := by
  simpa only [Measure.prod_smul_left, raySlabConstant] using
    (Measure.prod_mono (beta_slab_dominated hp hε) (le_refl ν))

include hp hε in
theorem ray_ae_sections {E : Type*} {f g : ℝ × β → E}
    (he : f =ᵐ[(beta p).prod ν] g) :
    ∀ᵐ y ∂ν, (fun s => f (s, y)) =ᵐ[volume.restrict (Ioo ε 1)] (fun s => g (s, y)) := by
  have hm : (volume.restrict (Ioo ε 1)).prod ν ≪ (beta p).prod ν :=
    Measure.absolutelyContinuous_of_le_smul (raySlab_dominated ν hp hε)
  have hsl := hm.ae_eq he
  have hs := (Measure.measurePreserving_swap
    (μ := ν) (ν := volume.restrict (Ioo ε 1))).quasiMeasurePreserving.ae_eq hsl
  exact Measure.ae_ae_of_ae_prod hs

include hp in
theorem beta_local_weak_sections_closed
    {F G : ℕ → Lp ℝ 2 ((beta p).prod ν)}
    {f g : Lp ℝ 2 ((beta p).prod ν)}
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g))
    (hseq : ∀ n, ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᵐ y ∂ν,
      RealLine.HasWeakDerivative (Ioo a 1)
        (fun s => F n (s, y)) (fun s => G n (s, y))) :
    ∀ᵐ y ∂ν, ∀ a ∈ Ioo (0 : ℝ) 1,
      RealLine.HasWeakDerivative (Ioo a 1) (fun s => f (s, y)) (fun s => g (s, y)) := by
  have hc (j : ℕ) : ∀ᵐ y ∂ν,
      RealLine.HasWeakDerivative (Ioo (RealLine.endpointSequence 1 j) 1)
        (fun s => f (s, y)) (fun s => g (s, y)) := by
    have he := RealLine.endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j
    have he1 := RealLine.endpointSequence_lt (by norm_num : (0 : ℝ) < 1) j
    exact L2Sections.weak_sections_of_dominated_tendsto (raySlabConstant_ne_top hp he)
      (raySlab_dominated ν hp he) hF hG (fun n => hseq n _ ⟨he, he1⟩)
  filter_upwards [ae_all_iff.mpr hc] with y hy
  exact RealLine.local_weak_of_countable_slabs hy

include hp in
theorem beta_ae_of_local_volume {P : ℝ → Prop}
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᵐ s ∂volume.restrict (Ioo a 1), P s) :
    ∀ᵐ s ∂beta p, P s := by
  have hv := RealLine.ae_unit_of_ae_slabs (fun j => h _
    ⟨RealLine.endpointSequence_pos (by norm_num : (0 : ℝ) < 1) j,
      RealLine.endpointSequence_lt (by norm_num : (0 : ℝ) < 1) j⟩)
  rw [beta_density hp]
  exact (withDensity_absolutelyContinuous _ _).ae_le hv

include hp in
theorem beta_local_ac_sections
    {f g : Lp ℝ 2 ((beta p).prod ν)}
    (hw : ∀ᵐ y ∂ν, ∀ a ∈ Ioo (0 : ℝ) 1,
      RealLine.HasWeakDerivative (Ioo a 1) (fun s => f (s, y)) (fun s => g (s, y))) :
    ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
      H =ᵐ[beta p] (fun s => f (s, y)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y))) ∧
      MemLp H 2 (beta p) ∧ MemLp (fun s => g (s, y)) 2 (beta p) := by
  filter_upwards [hw, L2Sections.memLp_left_ae (Lp.memLp f),
    L2Sections.memLp_left_ae (Lp.memLp g)] with y hy hfy hgy
  obtain ⟨H, hH⟩ := RealLine.local_weak_primitive hy
  have he : H =ᵐ[beta p] (fun s => f (s, y)) :=
    beta_ae_of_local_volume hp (fun a ha => (hH a ha).2.1)
  exact ⟨H, fun a ha => (hH a ha).1, he,
    fun a ha => (hH a ha).2.2.mono fun _ hs => hs.deriv,
    hfy.ae_eq he.symm, hgy⟩

end HotSpots.Barrel
