import HotSpots.Sobolev.Approximation.WeakAffinePullback

/-! Translation of actual weak pairs, with exact restricted-volume transport. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

namespace Translation

variable {d : ℕ}

def domain (a : Space d) (K : Set (Space d)) : Set (Space d) :=
  (fun x => x + a) ⁻¹' K

theorem preserving (a : Space d) (K : Set (Space d)) :
    MeasurePreserving (fun x => x + a) (volume.restrict (domain a K)) (volume.restrict K) := by
  refine ⟨measurable_id.add_const a, ?_⟩
  have h := (Homeomorph.addRight a).toMeasurableEquiv.restrict_map volume K
  change (Measure.map (fun x : Space d => x + a) volume).restrict K =
    Measure.map (fun x => x + a) (volume.restrict (domain a K)) at h
  rw [← h, (measurePreserving_add_right volume a).map_eq]

theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Space d) (K : Set (Space d)) (f : Space d → E) :
    (∫ x in domain a K, f (x + a)) = ∫ x in K, f x :=
  (preserving a K).integral_comp (Homeomorph.addRight a).measurableEmbedding f

theorem memLp {E : Type*} [NormedAddCommGroup E] (a : Space d)
    {K : Set (Space d)} {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (fun x => f (x + a)) 2 (volume.restrict (domain a K)) :=
  hf.comp_measurePreserving (preserving a K)

theorem congr_ae {E : Type*} (a : Space d) {K : Set (Space d)}
    {f g : Space d → E} (he : f =ᵐ[volume.restrict K] g) :
    (fun x => f (x + a)) =ᵐ[volume.restrict (domain a K)] (fun x => g (x + a)) :=
  (preserving a K).quasiMeasurePreserving.ae_eq he

theorem domain_open (a : Space d) {K : Set (Space d)} (ho : IsOpen K) :
    IsOpen (domain a K) := ho.preimage (continuous_id.add_const a)

end Translation

theorem HasH1Gradient.translate {d : ℕ} {K : Set (Space d)}
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient K f G) (a : Space d) :
    HasH1Gradient (Translation.domain a K) (fun x => f (x + a)) (fun x => G (x + a)) := by
  have h := (hf.affine_pullback ((2 : ℝ)⁻¹ • a) (t := -1) (by norm_num)).affine_pullback
    0 (t := -1) (by norm_num)
  have he (x : Space d) :
      ConvexDomain.homothety ((2 : ℝ)⁻¹ • a) (-1) (ConvexDomain.homothety 0 (-1) x) = x + a := by
    dsimp [ConvexDomain.homothety]
    module
  simpa only [Translation.domain, Set.preimage_preimage, Function.comp_def,
    neg_one_smul, neg_neg, he] using h

end HotSpots
