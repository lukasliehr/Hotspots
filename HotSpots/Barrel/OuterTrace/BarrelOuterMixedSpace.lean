import HotSpots.Barrel.OuterTrace.BarrelOuterTraceTruncation
import HotSpots.Spectrum.Forms.CompactSubspaceSpectrum

/-! The actual outer trace kernel, its compact dense inclusion, and lattice stability. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hD : IsBoundedConvexDomain D) (hconc : ConcaveOn ℝ (closure D) R)
  (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)

local notation "V" => W.onBarrel p ho hR
local notation "Tr" => outerTrace hp W ho hR hD hconc hpositive hbound
local notation "oK" => domain_open p ho hR
local notation "bK" => domain_bounded p (And.left (And.right (And.right hD))) hR
local notation "cK" => domain_convex p (And.right (And.right (And.right hD))) hconc
local notation "nK" => domain_nonempty p (And.left hD) hpositive

def outerMixedSpace : Submodule ℝ (graph V) := LinearMap.ker (Tr).toLinearMap

local notation "S" => outerMixedSpace hp W ho hR hD hconc hpositive hbound

theorem mem_outerMixedSpace (u : graph V) : u ∈ S ↔ Tr u = 0 := Iff.rfl

theorem outerMixedSpace_closed : IsClosed (S : Set (graph V)) := (Tr).isClosed_ker

instance outerMixedSpace_complete : CompleteSpace S :=
  (outerMixedSpace_closed hp W ho hR hD hconc hpositive hbound).completeSpace_coe

theorem supported_weak_pair_mem_outerMixedSpace {f : Space (k + p) → ℝ}
    {G : Space (k + p) → Space (k + p)} (hf : HasH1Gradient (domain p D R) f G)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ domain p D R) :
    ofHasH1Gradient V hf ∈ S :=
  outerTrace_zero_of_supported_weak_pair hp W ho hR hD hconc hpositive hbound hf hc hs

theorem testPair_mem_outerMixedSpace (φ : Sobolev.Test (domain p D R)) :
    testPair V φ ∈ S := by
  have he : testPair V φ =
      ofHasH1Gradient V (hasH1Gradient_test (K := domain p D R) φ.smooth φ.compact) := by
    apply scalarMap_injective V oK
    rw [testPair, scalar_graphEquiv]
    apply Lp.ext
    exact (((V).fromBase_ae ℝ _).trans ((V).ae_iff.mpr (Sobolev.scalar_ofHasH1Gradient _))).trans
      (scalar_ofHasH1Gradient V _).symm
  rw [he]
  exact supported_weak_pair_mem_outerMixedSpace hp W ho hR hD hconc hpositive hbound
    _ φ.compact φ.supported

def outerMixedInclusion : S →L[ℝ] ScalarL2 V := subspaceScalarMap V S

local notation "J" => outerMixedInclusion hp W ho hR hD hconc hpositive hbound

theorem outerMixed_inclusion_norm_le_one : ‖J‖ ≤ 1 := subspaceScalarMap_norm_le_one V S

theorem outerMixed_inclusion_injective : Function.Injective J :=
  subspaceScalarMap_injective V S oK

theorem outerMixed_inclusion_compact : IsCompactOperator J :=
  subspaceScalarMap_isCompactOperator V S oK bK cK

theorem outerMixed_inclusion_dense : DenseRange J :=
  subspaceScalarMap_denseRange V S oK
    (outerMixedSpace_closed hp W ho hR hD hconc hpositive hbound)
    (testPair_mem_outerMixedSpace hp W ho hR hD hconc hpositive hbound)

theorem outerMixed_variational_energy (u v : S) :
    Variational.energy J u v = energy V u.val v.val :=
  subspace_variational_energy V S u v

theorem outerMixedSpace_comp (u v : graph V) (hu : u ∈ S)
    {F : ℝ → ℝ} (hF : Continuous F) (hF0 : F 0 = 0)
    (he : scalarMap V v =ᵐ[(V).measure] (fun z => F (scalarMap V u z))) :
    v ∈ S := by
  have htu : Tr u =ᵐ[rayParameterMeasure p D R W.ennDensity] (fun _ => 0) := by
    rw [(mem_outerMixedSpace hp W ho hR hD hconc hpositive hbound u).mp hu]
    exact Lp.coeFn_zero _ _ _
  apply (mem_outerMixedSpace hp W ho hR hD hconc hpositive hbound v).mpr
  apply Lp.ext
  filter_upwards [outerTrace_comp hp W ho hR hD hconc hpositive hbound u v hF he,
    htu, Lp.coeFn_zero ℝ 2 (rayParameterMeasure p D R W.ennDensity)] with y hv hu0 hz
  rw [hv, hu0, hF0, hz, Pi.zero_apply]

theorem positivePart_mem_outerMixedSpace (u : S) :
    positivePart V oK bK cK nK u.val ∈ S :=
  outerMixedSpace_comp hp W ho hR hD hconc hpositive hbound u.val _ u.property
    (continuous_id.max continuous_const) (max_self 0)
    (positivePart_scalar V oK bK cK nK u.val)

theorem negativePart_mem_outerMixedSpace (u : S) :
    negativePart V oK bK cK nK u.val ∈ S :=
  outerMixedSpace_comp hp W ho hR hD hconc hpositive hbound u.val _ u.property
    (continuous_id.neg.max continuous_const) (by simp)
    (negativePart_scalar V oK bK cK nK u.val)

end HotSpots.Barrel
