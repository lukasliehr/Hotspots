import HotSpots.Sobolev.Cylinder.CylinderWeightedTrace
import HotSpots.Spectrum.Forms.CompactSubspaceSpectrum

/-! The actual zero-left-trace cylinder form space is a complete Hilbert
space with compact, injective, dense scalar inclusion and no constant mode. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

def mixedSpace : Submodule ℝ (graph W) :=
  LinearMap.ker (weightedTrace hA ho hb hc hn W false).toLinearMap

theorem mem_mixedSpace (u : graph W) :
    u ∈ mixedSpace hA ho hb hc hn W ↔ weightedTrace hA ho hb hc hn W false u = 0 := Iff.rfl

theorem mixedSpace_closed : IsClosed (mixedSpace hA ho hb hc hn W : Set (graph W)) :=
  (weightedTrace hA ho hb hc hn W false).isClosed_ker

instance mixedSpace_complete : CompleteSpace (mixedSpace hA ho hb hc hn W) :=
  (mixedSpace_closed hA ho hb hc hn W).completeSpace_coe

theorem testPair_mem_mixedSpace (φ : Sobolev.Test (domain A B)) :
    testPair W φ ∈ mixedSpace hA ho hb hc hn W := by
  rw [mem_mixedSpace]
  have hbase : toBaseGraph W (testPair W φ) =
      Sobolev.ofHasH1Gradient (hasH1Gradient_test (K := domain A B) φ.smooth φ.compact) :=
    (graphEquiv W).symm_apply_apply _
  change trace hA ho hb hc hn false (toBaseGraph W (testPair W φ)) = 0
  rw [hbase]
  exact trace_zero_of_supported hA ho hb hc hn false _ φ.smooth.continuous φ.supported
    (Sobolev.scalar_ofHasH1Gradient _)

theorem mixedSpace_no_nonzero_constant (u : mixedSpace hA ho hb hc hn W)
    (hu : ∃ c : ℝ, scalarMap W u.val =ᵐ[W.measure] (fun _ => c)) : u = 0 := by
  obtain ⟨c, hcu⟩ := hu
  let : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have htr : weightedTrace hA ho hb hc hn W false u.val = c • FiniteMean.oneL2 (volume.restrict B) :=
    (FiniteMean.ae_constant_iff _ _ c).mp (weightedTrace_constant_ae hA ho hb hc hn W false u.val c hcu)
  have hz : c • FiniteMean.oneL2 (volume.restrict B) = 0 := htr.symm.trans u.property
  have hc0 : c = 0 := (smul_eq_zero.mp hz).resolve_right
    (FiniteMean.oneL2_ne_zero _ (open_domain_measure_ne_zero ho hn))
  apply Subtype.ext
  apply scalarMap_injective W (domain_open ho)
  change scalarMap W u.val = scalarMap W (0 : graph W)
  rw [map_zero]
  exact Lp.ext ((hcu.trans (Eventually.of_forall fun _ => hc0)).trans (Lp.coeFn_zero _ _ _).symm)

def mixedInclusion : mixedSpace hA ho hb hc hn W →L[ℝ] ScalarL2 W :=
  subspaceScalarMap W (mixedSpace hA ho hb hc hn W)

theorem mixed_inclusion_norm_le_one : ‖mixedInclusion hA ho hb hc hn W‖ ≤ 1 :=
  subspaceScalarMap_norm_le_one W (mixedSpace hA ho hb hc hn W)

theorem mixed_inclusion_injective : Function.Injective (mixedInclusion hA ho hb hc hn W) :=
  subspaceScalarMap_injective W (mixedSpace hA ho hb hc hn W) (domain_open ho)

theorem mixed_inclusion_compact : IsCompactOperator (mixedInclusion hA ho hb hc hn W) :=
  subspaceScalarMap_isCompactOperator W (mixedSpace hA ho hb hc hn W)
    (domain_open ho) (domain_bounded hb) (domain_convex hc)

theorem mixed_inclusion_dense : DenseRange (mixedInclusion hA ho hb hc hn W) :=
  subspaceScalarMap_denseRange W (mixedSpace hA ho hb hc hn W) (domain_open ho)
    (mixedSpace_closed hA ho hb hc hn W) (testPair_mem_mixedSpace hA ho hb hc hn W)

theorem mixed_variational_energy (u v : mixedSpace hA ho hb hc hn W) :
    Variational.energy (mixedInclusion hA ho hb hc hn W) u v = energy W u.val v.val :=
  subspace_variational_energy W (mixedSpace hA ho hb hc hn W) u v

theorem mixed_energy_zero_excluded (u : mixedSpace hA ho hb hc hn W)
    (hu : Variational.energy (mixedInclusion hA ho hb hc hn W) u u = 0) :
    mixedInclusion hA ho hb hc hn W u = 0 := by
  let : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  exact subspace_zero_excluded W (mixedSpace hA ho hb hc hn W) (domain_open ho)
    (domain_convex hc).isPreconnected (mixedSpace_no_nonzero_constant hA ho hb hc hn W) u hu

end HotSpots.Cylinder
