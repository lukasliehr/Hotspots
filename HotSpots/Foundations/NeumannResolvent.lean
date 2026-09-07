import HotSpots.Foundations.DomainSobolev
import HotSpots.Foundations.SmoothGradient
import HotSpots.Foundations.EigenfunctionBridge

/-!
# The actual variational Neumann resolvent

The complete weak graph constructs the solution by the adjoint of its scalar
inclusion. Compactness is not assumed or asserted here; that is a separate
obligation of the spectral route. Blueprint: `prop:neumann-resolvent`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

/-- Riesz solution of the graph variational equation. -/
def resolventLift (K : Set (Space d)) : ScalarL2 K →L[ℝ] graph K :=
  (scalarMap K).adjoint

/-- The bounded Neumann resolvent `(I + A)⁻¹` on L². -/
def resolvent (K : Set (Space d)) : ScalarL2 K →L[ℝ] ScalarL2 K :=
  (scalarMap K).comp (resolventLift K)

theorem scalarMap_norm_le_one (K : Set (Space d)) : ‖scalarMap K‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa using norm_scalarMap_le u

theorem resolventLift_norm_le_one (K : Set (Space d)) : ‖resolventLift K‖ ≤ 1 := by
  simpa only [resolventLift, LinearIsometryEquiv.norm_map] using scalarMap_norm_le_one K

theorem resolvent_contraction (f : ScalarL2 K) : ‖resolvent K f‖ ≤ ‖f‖ := by
  apply (norm_scalarMap_le (resolventLift K f)).trans
  exact ((resolventLift K).le_opNorm f).trans
    (by simpa using mul_le_mul_of_nonneg_right (resolventLift_norm_le_one K) (norm_nonneg f))

theorem resolventLift_variational (f : ScalarL2 K) (w : graph K) :
    inner ℝ (scalarMap K (resolventLift K f)) (scalarMap K w) +
      energy (resolventLift K f) w = inner ℝ f (scalarMap K w) := by
  rw [← graph_inner]
  exact (scalarMap K).adjoint_inner_left w f

theorem resolventLift_unique (f : ScalarL2 K) (u : graph K)
    (hu : ∀ w : graph K, inner ℝ (scalarMap K u) (scalarMap K w) +
      energy u w = inner ℝ f (scalarMap K w)) : u = resolventLift K f := by
  apply ext_inner_right ℝ
  intro w
  rw [graph_inner, hu, ← resolventLift_variational f w, ← graph_inner]

theorem resolvent_inner (f g : ScalarL2 K) :
    inner ℝ (resolvent K f) g = inner ℝ (resolventLift K f) (resolventLift K g) := by
  exact ((scalarMap K).adjoint_inner_right (resolventLift K f) g).symm

theorem resolvent_symmetric (K : Set (Space d)) : (resolvent K).IsSymmetric := by
  intro f g
  change inner ℝ (resolvent K f) g = inner ℝ f (resolvent K g)
  calc
    _ = inner ℝ (resolventLift K f) (resolventLift K g) := resolvent_inner f g
    _ = inner ℝ (resolventLift K g) (resolventLift K f) := real_inner_comm _ _
    _ = inner ℝ (resolvent K g) f := (resolvent_inner g f).symm
    _ = _ := real_inner_comm _ _

theorem resolvent_selfAdjoint (K : Set (Space d)) : IsSelfAdjoint (resolvent K) :=
  (resolvent_symmetric K).isSelfAdjoint

theorem resolvent_nonneg (f : ScalarL2 K) : 0 ≤ inner ℝ (resolvent K f) f := by
  rw [resolvent_inner]
  exact real_inner_self_nonneg

/-- Compact smooth tests separate L² functions on an open set. -/
theorem eq_zero_of_test_integrals (hK : IsOpen K) (f : ScalarL2 K)
    (hf : ∀ φ : Test K, (∫ x in K, φ x * f x) = 0) : f = 0 := by
  apply Lp.ext
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((Lp.memLp f).locallyIntegrable (by norm_num))
  have hz : ∀ᵐ x ∂(volume.restrict K), f x = 0 := by
    apply (ae_restrict_iff' hK.measurableSet).mpr
    apply hK.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hc hs
    have hext : (∫ x in K, φ x * f x) = ∫ x, φ x * f x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
    simpa only [smul_eq_mul, ← hext] using hf ⟨φ, hφ, hc, hs⟩
  filter_upwards [hz, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict K)]
    with x hx hzero
  exact hx.trans hzero.symm

theorem resolventLift_eq_zero (hK : IsOpen K) (f : ScalarL2 K)
    (hf : resolventLift K f = 0) : f = 0 := by
  apply eq_zero_of_test_integrals hK f
  intro φ
  let u : graph K := ofHasH1Gradient (hasH1Gradient_test (K := K) φ.smooth φ.compact)
  have hi : inner ℝ f (scalarMap K u) = 0 := by
    rw [← (scalarMap K).adjoint_inner_left u f]
    change inner ℝ (resolventLift K f) u = 0
    rw [hf, inner_zero_left]
  rw [L2.inner_def] at hi
  convert hi using 1
  apply integral_congr_ae
  filter_upwards [scalar_ofHasH1Gradient
    (hasH1Gradient_test (K := K) φ.smooth φ.compact)] with x hx
  change φ x * f x = inner ℝ (f x) (scalarMap K u x)
  change scalarMap K u x = φ x at hx
  simp [hx, RCLike.inner_apply]

theorem resolventLift_injective (hK : IsOpen K) : Function.Injective (resolventLift K) := by
  intro f g h
  apply sub_eq_zero.mp
  apply resolventLift_eq_zero hK
  rw [map_sub, h, sub_self]

theorem resolvent_injective (hK : IsOpen K) : Function.Injective (resolvent K) :=
  (scalarMap_injective hK).comp (resolventLift_injective hK)

private theorem denseRange_of_adjoint_injective
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Function.Injective T.adjoint) : DenseRange T := by
  have hker : T.adjoint.ker = ⊥ := LinearMap.ker_eq_bot.mpr hT
  have h := T.adjoint.orthogonal_ker
  rw [ContinuousLinearMap.adjoint_adjoint, hker] at h
  change Dense (T.range : Set F)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (by simpa using h.symm)

theorem scalarMap_denseRange (hK : IsOpen K) : DenseRange (scalarMap K) :=
  denseRange_of_adjoint_injective (scalarMap K) (resolventLift_injective hK)

/-- The spectral stage must prove this compact-inclusion premise for its domains. -/
theorem resolvent_compact_of_inclusion
    (h : IsCompactOperator (scalarMap K)) : IsCompactOperator (resolvent K) :=
  h.comp_clm (resolventLift K)

/-- The form eigenvalue μ corresponds to the resolvent multiplier `(1 + μ)⁻¹`.
The division-free identity also covers the algebraic interface before positivity is used. -/
theorem IsFormEigenfunction.resolvent_identity {μ : ℝ} {u : graph K}
    (hu : IsFormEigenfunction μ u) :
    resolvent K ((1 + μ) • scalarMap K u) = scalarMap K u := by
  have hlift : u = resolventLift K ((1 + μ) • scalarMap K u) := by
    apply resolventLift_unique
    intro w
    rw [hu.2 w, real_inner_smul_left]
    ring
  change scalarMap K (resolventLift K ((1 + μ) • scalarMap K u)) = scalarMap K u
  rw [← hlift]

end HotSpots.Sobolev
