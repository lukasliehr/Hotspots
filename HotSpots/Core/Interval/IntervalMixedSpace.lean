import HotSpots.Sobolev.Interval.IntervalTraces
import HotSpots.Spectrum.Forms.CompactSubspaceSpectrum

/-! The actual weighted zero-left-trace form domain and its compact inclusion. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem domain_convex (A : ℝ) : Convex ℝ (domain A) :=
  (convex_Ioo 0 A).linear_preimage coordinate.toLinearMap

theorem domain_bounded (A : ℝ) : Bornology.IsBounded (domain A) := by
  apply ((isCompact_Icc.image point.continuous).isBounded :
    Bornology.IsBounded (point '' Icc 0 A)).subset
  intro x hx
  exact ⟨coordinate x, Ioo_subset_Icc_self hx, point_coordinate x⟩

theorem domain_nonempty {A : ℝ} (hA : 0 < A) : (domain A).Nonempty := by
  refine ⟨point (A / 2), ?_⟩
  change coordinate (point (A / 2)) ∈ Ioo 0 A
  simp only [coordinate_point, mem_Ioo]
  constructor <;> linarith

instance domain_finiteMeasure (A : ℝ) : IsFiniteMeasure (volume.restrict (domain A)) :=
  ⟨by simpa using (domain_bounded A).measure_lt_top (μ := volume)⟩

def weightedLeftTrace {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) : graph w →L[ℝ] ℝ :=
  (leftTrace hA).comp (toBaseGraph w)

def mixedSpace {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) : Submodule ℝ (graph w) :=
  LinearMap.ker (weightedLeftTrace hA w).toLinearMap

theorem mem_mixedSpace {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) (u : graph w) :
    u ∈ mixedSpace hA w ↔ weightedLeftTrace hA w u = 0 := Iff.rfl

theorem mixedSpace_closed {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) :
    IsClosed (mixedSpace hA w : Set (graph w)) := (weightedLeftTrace hA w).isClosed_ker

instance mixedSpace_complete {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) :
    CompleteSpace (mixedSpace hA w) := (mixedSpace_closed hA w).completeSpace_coe

theorem toBaseGraph_scalar_ae {A : ℝ} (w : Weight (domain A)) (u : graph w) :
    Sobolev.scalarMap (domain A) (toBaseGraph w u) =ᵐ[volume.restrict (domain A)] scalarMap w u :=
  w.toBase_ae ℝ (scalarMap w u)

theorem weightedLeftTrace_of_constant {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (u : graph w) (c : ℝ) (hu : scalarMap w u =ᵐ[w.measure] (fun _ => c)) :
    weightedLeftTrace hA w u = c := by
  apply representative_eq hA (toBaseGraph w u) continuousOn_const _ ⟨le_rfl, hA.le⟩
  exact ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae_eq
    ((toBaseGraph_scalar_ae w u).trans (w.ae_iff.mp hu))).symm

theorem testPair_mem_mixedSpace {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (φ : Sobolev.Test (domain A)) : testPair w φ ∈ mixedSpace hA w := by
  rw [mem_mixedSpace]
  have hbase : toBaseGraph w (testPair w φ) =
      Sobolev.ofHasH1Gradient (hasH1Gradient_test (K := domain A) φ.smooth φ.compact) :=
    (graphEquiv w).symm_apply_apply _
  change leftTrace hA (toBaseGraph w (testPair w φ)) = 0
  rw [hbase]
  change evaluation hA 0 _ (Sobolev.ofHasH1Gradient _) = 0
  refine (evaluation_of_weak_pair hA
    (hasH1Gradient_test (K := domain A) φ.smooth φ.compact)
    (φ.smooth.continuous.comp point.continuous).continuousOn
    (show (0 : ℝ) ∈ Icc 0 A from ⟨le_rfl, hA.le⟩)).trans ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have h := φ.supported hx
  change coordinate (point 0) ∈ Ioo 0 A at h
  simp only [coordinate_point, mem_Ioo, lt_self_iff_false, false_and] at h

theorem mixedSpace_no_nonzero_constant {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (u : mixedSpace hA w) (hu : ∃ c : ℝ, scalarMap w u.val =ᵐ[w.measure] (fun _ => c)) : u = 0 := by
  obtain ⟨c, hc⟩ := hu
  have h0 : weightedLeftTrace hA w u.val = 0 := u.property
  have hc0 : c = 0 := (weightedLeftTrace_of_constant hA w u.val c hc).symm.trans h0
  apply Subtype.ext
  apply scalarMap_injective w (domain_open A)
  change scalarMap w u.val = scalarMap w (0 : graph w)
  rw [map_zero]
  apply Lp.ext
  exact (hc.trans (Eventually.of_forall fun _ => hc0)).trans (Lp.coeFn_zero _ _ _).symm

theorem weighted_inclusion_compact {A : ℝ} (w : Weight (domain A)) :
    IsCompactOperator (scalarMap w) :=
  scalarMap_isCompactOperator w (domain_open A) (domain_bounded A) (domain_convex A)

theorem mixed_inclusion_compact {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) :
    IsCompactOperator (subspaceScalarMap w (mixedSpace hA w)) :=
  (weighted_inclusion_compact w).comp_clm (mixedSpace hA w).subtypeL

theorem mixed_inclusion_dense {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) :
    DenseRange (subspaceScalarMap w (mixedSpace hA w)) :=
  subspaceScalarMap_denseRange w (mixedSpace hA w) (domain_open A)
    (mixedSpace_closed hA w) (testPair_mem_mixedSpace hA w)

theorem mixed_energy_zero_excluded {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (u : mixedSpace hA w) (hu : Variational.energy (subspaceScalarMap w (mixedSpace hA w)) u u = 0) :
    subspaceScalarMap w (mixedSpace hA w) u = 0 :=
  subspace_zero_excluded w (mixedSpace hA w) (domain_open A) (domain_convex A).isPreconnected
    (mixedSpace_no_nonzero_constant hA w) u hu

end HotSpots.Interval
