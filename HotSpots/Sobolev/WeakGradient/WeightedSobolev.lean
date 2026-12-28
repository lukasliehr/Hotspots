import HotSpots.Sobolev.WeakGradient.DomainSobolev
import HotSpots.Sobolev.WeakGradient.WeightedMeasure
import HotSpots.Sobolev.WeakGradient.SmoothGradient

/-!
# The actual weighted weak-gradient Hilbert graph

Only the L² norm and energy are weighted. The distributional derivative
identity remains the original identity against restricted Lebesgue measure.
The graph is a closed preimage under the canonical L² equivalence, so its
completeness follows from an actual construction.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

abbrev Weight (K : Set (Space d)) := BoundedWeight (volume.restrict K)
abbrev ScalarL2 (w : Weight K) := Lp ℝ 2 w.measure
abbrev VectorL2 (w : Weight K) := Lp (Space d) 2 w.measure
abbrev Ambient (w : Weight K) := WithLp 2 (ScalarL2 w × VectorL2 w)

def HasWeightedH1Gradient (w : Weight K) (f : Space d → ℝ) (G : Space d → Space d) : Prop :=
  MemLp f 2 w.measure ∧ MemLp G 2 w.measure ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    ∀ v : Space d, (∫ x in K, f x * (fderiv ℝ φ x) v) =
      -(∫ x in K, inner ℝ (G x) v * φ x)

theorem hasWeightedH1Gradient_iff (w : Weight K) {f : Space d → ℝ} {G : Space d → Space d} :
    HasWeightedH1Gradient w f G ↔ HasH1Gradient K f G :=
  ⟨fun h => ⟨w.memLp_iff.mp h.1, w.memLp_iff.mp h.2.1, h.2.2⟩,
    fun h => ⟨w.memLp_iff.mpr h.1, w.memLp_iff.mpr h.2.1, h.2.2⟩⟩

theorem hasWeightedH1Gradient_of_contDiff (w : Weight K) {f : Space d → ℝ}
    (hf : ContDiff ℝ 1 f) (hf₂ : MemLp f 2 w.measure)
    (hG₂ : MemLp (gradient f) 2 w.measure) :
    HasWeightedH1Gradient w f (gradient f) :=
  (hasWeightedH1Gradient_iff w).mpr
    (hasH1Gradient_of_contDiff hf (w.memLp_iff.mp hf₂) (w.memLp_iff.mp hG₂))

theorem hasWeightedH1Gradient_test (w : Weight K) {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasWeightedH1Gradient w f (gradient f) :=
  (hasWeightedH1Gradient_iff w).mpr (hasH1Gradient_test hf hc)

theorem hasWeightedH1Gradient_const (w : Weight K)
    [IsFiniteMeasure (volume.restrict K)] (c : ℝ) :
    HasWeightedH1Gradient w (fun _ => c) (fun _ => 0) :=
  (hasWeightedH1Gradient_iff w).mpr (hasH1Gradient_const K c)

def ambientEquiv (w : Weight K) : Sobolev.Ambient K ≃L[ℝ] Ambient w :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Sobolev.ScalarL2 K) (Sobolev.VectorL2 K)).trans
    (((w.lpEquiv ℝ).prodCongr (w.lpEquiv (Space d))).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 w) (VectorL2 w)).symm)

@[simp] theorem ambientEquiv_fst (w : Weight K) (F : Sobolev.Ambient K) :
    (ambientEquiv w F).fst = w.fromBase ℝ F.fst := rfl

@[simp] theorem ambientEquiv_snd (w : Weight K) (F : Sobolev.Ambient K) :
    (ambientEquiv w F).snd = w.fromBase (Space d) F.snd := rfl

@[simp] theorem ambientEquiv_symm_fst (w : Weight K) (F : Ambient w) :
    ((ambientEquiv w).symm F).fst = w.toBase ℝ F.fst := rfl

@[simp] theorem ambientEquiv_symm_snd (w : Weight K) (F : Ambient w) :
    ((ambientEquiv w).symm F).snd = w.toBase (Space d) F.snd := rfl

def graph (w : Weight K) : Submodule ℝ (Ambient w) :=
  (Sobolev.graph K).comap (ambientEquiv w).symm.toLinearMap

theorem mem_graph_iff (w : Weight K) (F : Ambient w) :
    F ∈ graph w ↔ HasH1Gradient K F.fst F.snd := by
  rw [graph, Submodule.mem_comap, Sobolev.mem_graph_iff]
  change HasH1Gradient K (w.toBase ℝ F.fst) (w.toBase (Space d) F.snd) ↔ _
  exact ⟨fun h => h.congr (w.toBase_ae ℝ F.fst) (w.toBase_ae (Space d) F.snd),
    fun h => h.congr (w.toBase_ae ℝ F.fst).symm (w.toBase_ae (Space d) F.snd).symm⟩

theorem graph_isClosed (w : Weight K) : IsClosed (graph w : Set (Ambient w)) :=
  (Sobolev.graph_isClosed K).preimage (ambientEquiv w).symm.continuous

instance graph_completeSpace (w : Weight K) : CompleteSpace (graph w) :=
  (graph_isClosed w).completeSpace_coe

def graphEquiv (w : Weight K) : Sobolev.graph K ≃L[ℝ] graph w :=
  ((ambientEquiv w).symm.ofSubmodule' (Sobolev.graph K)).symm

def toBaseGraph (w : Weight K) : graph w →L[ℝ] Sobolev.graph K :=
  (graphEquiv w).symm.toContinuousLinearMap

def fromBaseGraph (w : Weight K) : Sobolev.graph K →L[ℝ] graph w :=
  (graphEquiv w).toContinuousLinearMap

theorem norm_graphEquiv_sq_le (w : Weight K) (u : Sobolev.graph K) :
    ‖graphEquiv w u‖ ^ 2 ≤ (w.upper : ℝ) * ‖u‖ ^ 2 := by
  change ‖ambientEquiv w u.val‖ ^ 2 ≤ (w.upper : ℝ) * ‖u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [ambientEquiv_fst, ambientEquiv_snd]
  rw [mul_add]
  exact add_le_add (w.norm_fromBase_sq_le u.val.fst) (w.norm_fromBase_sq_le u.val.snd)

theorem lower_mul_norm_graph_sq_le (w : Weight K) (u : Sobolev.graph K) :
    (w.lower : ℝ) * ‖u‖ ^ 2 ≤ ‖graphEquiv w u‖ ^ 2 := by
  change (w.lower : ℝ) * ‖u.val‖ ^ 2 ≤ ‖ambientEquiv w u.val‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [ambientEquiv_fst, ambientEquiv_snd]
  rw [mul_add]
  exact add_le_add (w.lower_mul_norm_sq_le u.val.fst) (w.lower_mul_norm_sq_le u.val.snd)

def scalarMap (w : Weight K) : graph w →L[ℝ] ScalarL2 w :=
  (WithLp.fstL 2 ℝ (ScalarL2 w) (VectorL2 w)).comp (graph w).subtypeL

def gradientMap (w : Weight K) : graph w →L[ℝ] VectorL2 w :=
  (WithLp.sndL 2 ℝ (ScalarL2 w) (VectorL2 w)).comp (graph w).subtypeL

theorem norm_scalarMap_le (w : Weight K) (u : graph w) : ‖scalarMap w u‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le (ScalarL2 w) u.val

theorem norm_gradientMap_le (w : Weight K) (u : graph w) : ‖gradientMap w u‖ ≤ ‖u‖ :=
  WithLp.norm_snd_le (ScalarL2 w) u.val

theorem scalarMap_norm_le_one (w : Weight K) : ‖scalarMap w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa using norm_scalarMap_le w u

theorem gradientMap_norm_le_one (w : Weight K) : ‖gradientMap w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa using norm_gradientMap_le w u

theorem hasH1Gradient (w : Weight K) (u : graph w) :
    HasH1Gradient K (scalarMap w u) (gradientMap w u) :=
  (mem_graph_iff w u.val).mp u.property

theorem scalarMap_injective (w : Weight K) (hK : IsOpen K) :
    Function.Injective (scalarMap w) := by
  intro u z h
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact h
  · apply Lp.ext
    apply w.absolutelyContinuous.ae_eq
    have hz : HasH1Gradient K (scalarMap w u) (gradientMap w z) := by
      rw [h]
      exact hasH1Gradient w z
    exact (hasH1Gradient w u).unique hz hK

def ofHasH1Gradient (w : Weight K) {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient K f G) : graph w :=
  ⟨WithLp.toLp 2 ((w.memLp_iff.mpr h.1).toLp f, (w.memLp_iff.mpr h.2.1).toLp G),
    (mem_graph_iff w _).mpr (h.congr
      (w.base_absolutelyContinuous.ae_eq (w.memLp_iff.mpr h.1).coeFn_toLp).symm
      (w.base_absolutelyContinuous.ae_eq (w.memLp_iff.mpr h.2.1).coeFn_toLp).symm)⟩

theorem scalar_ofHasH1Gradient (w : Weight K) {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient K f G) : scalarMap w (ofHasH1Gradient w h) =ᵐ[w.measure] f :=
  (w.memLp_iff.mpr h.1).coeFn_toLp

theorem gradient_ofHasH1Gradient (w : Weight K) {f : Space d → ℝ} {G : Space d → Space d}
    (h : HasH1Gradient K f G) : gradientMap w (ofHasH1Gradient w h) =ᵐ[w.measure] G :=
  (w.memLp_iff.mpr h.2.1).coeFn_toLp

def energy (w : Weight K) (u z : graph w) : ℝ :=
  inner ℝ (gradientMap w u) (gradientMap w z)

theorem energy_integral (w : Weight K) (u z : graph w) :
    energy w u z = ∫ x, inner ℝ (gradientMap w u x) (gradientMap w z x) ∂w.measure :=
  L2.inner_def _ _

theorem energy_density (w : Weight K) (u z : graph w) :
    energy w u z = ∫ x in K, (w.density x : ℝ) *
      inner ℝ (gradientMap w u x) (gradientMap w z x) := by
  rw [energy_integral, w.integral_density]
  rfl

theorem graph_inner (w : Weight K) (u z : graph w) :
    inner ℝ u z = inner ℝ (scalarMap w u) (scalarMap w z) + energy w u z := rfl

theorem graph_norm_sq_integral (w : Weight K) (u : graph w) :
    ‖u‖ ^ 2 = ∫ x in K, (w.density x : ℝ) *
      ((scalarMap w u x) ^ 2 + ‖gradientMap w u x‖ ^ 2) := by
  change ‖u.val‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2,
    BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  have hs : Integrable (fun x => ‖u.val.fst x‖ ^ 2) w.measure :=
    (Lp.memLp u.val.fst).norm.integrable_sq
  have hg : Integrable (fun x => ‖u.val.snd x‖ ^ 2) w.measure :=
    (Lp.memLp u.val.snd).norm.integrable_sq
  rw [← integral_add hs hg, w.integral_density]
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  rfl

theorem energy_nonneg (w : Weight K) (u : graph w) : 0 ≤ energy w u u :=
  real_inner_self_nonneg

theorem energy_symm (w : Weight K) (u z : graph w) : energy w u z = energy w z u :=
  real_inner_comm _ _

theorem energy_bound (w : Weight K) (u z : graph w) : |energy w u z| ≤ ‖u‖ * ‖z‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_gradientMap_le w u) (norm_gradientMap_le w z)
      (norm_nonneg _) (norm_nonneg _))

theorem continuous_energy (w : Weight K) :
    Continuous (fun p : graph w × graph w => energy w p.1 p.2) :=
  ((gradientMap w).continuous.comp continuous_fst).inner
    ((gradientMap w).continuous.comp continuous_snd)

end HotSpots.WeightedSobolev
