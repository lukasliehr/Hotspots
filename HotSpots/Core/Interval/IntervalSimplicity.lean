import HotSpots.Core.Interval.IntervalClassicalConverse

/-! Simplicity of both actual weighted interval form eigenproblems. Cauchy
uniqueness is transferred back to graph elements, including a.e. representatives.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem graph_eq_smul_of_real_ae {A : ℝ} (W : Weight (domain A)) (u v : graph W) (r : ℝ)
    (hreal : (scalarMap W v ∘ point) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun t => r * scalarMap W u (point t))) : v = r • u := by
  have hbase : scalarMap W v =ᵐ[volume.restrict (domain A)] (fun x => r * scalarMap W u x) := by
    have hi := ae_coordinate.mpr hreal
    filter_upwards [hi] with x hx
    simpa only [Function.comp_apply, point_coordinate] using hx
  apply scalarMap_injective W (domain_open A)
  rw [map_smul]
  apply Lp.ext
  filter_upwards [W.ae_iff.mpr hbase, Lp.coeFn_smul r (scalarMap W u)] with x hx hs
  rw [hs]
  exact hx

theorem representative_nonzero {A : ℝ} (W : Weight (domain A)) (u : graph W)
    (hu : scalarMap W u ≠ 0) {F : ℝ → ℝ}
    (hF : F =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap W u ∘ point)) :
    ∃ t ∈ Icc 0 A, F t ≠ 0 := by
  by_contra! h
  have hreal : (scalarMap W u ∘ point) =ᵐ[volume.restrict (Ioo 0 A)]
      (fun t => (0 : ℝ) * scalarMap W u (point t)) := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [← ht, h t (Ioo_subset_Icc_self htI), zero_mul]
  have hzero : u = 0 := by simpa only [zero_smul] using graph_eq_smul_of_real_ae W u u 0 hreal
  exact hu (by rw [hzero, map_zero])

theorem graph_eq_smul_of_classical {A μ : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (u v : graph W)
    (c : ClassicalFlux A μ w (scalarMap W u ∘ point) (coordinate ∘ gradientMap W u ∘ point))
    (d : ClassicalFlux A μ w (scalarMap W v ∘ point) (coordinate ∘ gradientMap W v ∘ point))
    (r : ℝ) (heq : ∀ t ∈ Icc 0 A, d.value t = r * c.value t) : v = r • u := by
  apply graph_eq_smul_of_real_ae W u v r
  filter_upwards [c.value_ae, d.value_ae, ae_restrict_mem measurableSet_Ioo] with t hc hd ht
  rw [← hd, heq t (Ioo_subset_Icc_self ht), hc]
  rfl

theorem neumann_form_classical_regularity {A μ : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (u : graph (continuousWeight hA w hw.continuousOn hp))
    (hu : Variational.IsEigenfunction (scalarMap (continuousWeight hA w hw.continuousOn hp)) μ u) :
    ∃ c : ClassicalFlux A μ w
      (scalarMap (continuousWeight hA w hw.continuousOn hp) u ∘ point)
      (coordinate ∘ gradientMap (continuousWeight hA w hw.continuousOn hp) u ∘ point),
        c.flux 0 = 0 ∧ c.flux A = 0 := by
  let W := continuousWeight hA w hw.continuousOn hp
  apply neumann_classical_regularity hA hw hp (weak_pair_of_original (hasH1Gradient W u))
  apply (neumannEquation_iff_original hA w hw.continuousOn hp (scalarMap W u) (gradientMap W u)).mpr
  intro v Dv hv
  exact form_weak_test W u hv
    ((variational_energy W u (ofHasH1Gradient W hv)).symm.trans (hu.2 _))

theorem neumann_form_simple {A μ : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (u v : graph (continuousWeight hA w hw.continuousOn hp))
    (hu : Variational.IsEigenfunction (scalarMap (continuousWeight hA w hw.continuousOn hp)) μ u)
    (hv : Variational.IsEigenfunction (scalarMap (continuousWeight hA w hw.continuousOn hp)) μ v) :
    ∃ r : ℝ, v = r • u := by
  obtain ⟨c, hc0, _hcA⟩ := neumann_form_classical_regularity hA w hw hp u hu
  obtain ⟨d, hd0, _hdA⟩ := neumann_form_classical_regularity hA w hw hp v hv
  obtain ⟨r, hr⟩ := c.proportional_neumann d hw.continuousOn hp
    (representative_nonzero _ u hu.1 c.value_ae) hc0 hd0
  exact ⟨r, graph_eq_smul_of_classical _ w u v c d r (fun t ht => (hr t ht).1)⟩

theorem graph_proportional_mixed {A μ : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (u v : graph W) (hu : scalarMap W u ≠ 0)
    (c : ClassicalFlux A μ w (scalarMap W u ∘ point) (coordinate ∘ gradientMap W u ∘ point))
    (d : ClassicalFlux A μ w (scalarMap W v ∘ point) (coordinate ∘ gradientMap W v ∘ point))
    (hc0 : c.value 0 = 0) (hd0 : d.value 0 = 0) : ∃ r : ℝ, v = r • u := by
  have hcne : ∃ t ∈ Icc 0 A, c.value t ≠ 0 := representative_nonzero W u hu c.value_ae
  obtain ⟨r, hr⟩ := c.proportional_mixed d hw hp hcne hc0 hd0
  exact ⟨r, graph_eq_smul_of_classical W w u v c d r (fun t ht => (hr t ht).1)⟩

theorem submodule_proportional {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) (u v : S) (h : ∃ r : ℝ, v.val = r • u.val) :
    ∃ r : ℝ, v = r • u := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, Subtype.ext hr⟩

theorem mixed_form_simple {A μ : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (u v : mixedSpace hA (continuousWeight hA w hw.continuousOn hp))
    (hu : Variational.IsEigenfunction (subspaceScalarMap (continuousWeight hA w hw.continuousOn hp)
      (mixedSpace hA (continuousWeight hA w hw.continuousOn hp))) μ u)
    (hv : Variational.IsEigenfunction (subspaceScalarMap (continuousWeight hA w hw.continuousOn hp)
      (mixedSpace hA (continuousWeight hA w hw.continuousOn hp))) μ v) :
    ∃ r : ℝ, v = r • u := by
  apply submodule_proportional _ u v
  obtain ⟨c, hc0, _hcA⟩ := mixed_form_classical_regularity hA w hw hp u hu
  obtain ⟨d, hd0, _hdA⟩ := mixed_form_classical_regularity hA w hw hp v hv
  exact graph_proportional_mixed _ w hw.continuousOn hp u.val v.val hu.1 c d hc0 hd0

end HotSpots.Interval
