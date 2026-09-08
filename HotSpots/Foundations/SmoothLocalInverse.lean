import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! A globally smooth map with an invertible derivative has a local inverse
smooth on one open neighborhood. This retains one common neighborhood for
all finite orders, by openness of invertibility and inverse differentiation. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_local_inverse (T : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ T.source) (hT : ContDiff ℝ ∞ T) (e : E ≃L[ℝ] F)
    (he : HasFDerivAt T e.toContinuousLinearMap x) :
    ∃ O : Set F, IsOpen O ∧ T x ∈ O ∧ ContDiffOn ℝ ∞ T.symm O := by
  have hn : {y : E | ∃ f : E ≃L[ℝ] F, f.toContinuousLinearMap = fderiv ℝ T y} ∈ 𝓝 x := by
    have hn := e.nhds
    rw [← he.fderiv] at hn
    exact (hT.continuous_fderiv (by simp)).continuousAt.preimage_mem_nhds hn
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hn
  refine ⟨T.target ∩ T.symm ⁻¹' V, T.isOpen_inter_preimage_symm hVo,
    ⟨T.map_source hx, by simpa only [mem_preimage, T.left_inv hx] using hxV⟩, ?_⟩
  intro y hy
  obtain ⟨f, hf⟩ := hV hy.2
  have hder : HasFDerivAt T f.toContinuousLinearMap (T.symm y) := by
    rw [hf]
    exact ((hT.differentiable (by simp)) _).hasFDerivAt
  exact (T.contDiffAt_symm hy.1 hder hT.contDiffAt).contDiffWithinAt

end HotSpots

namespace ImplicitFunctionData
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem exists_smooth_neighborhood (φ : ImplicitFunctionData ℝ E F G)
    (hl : ContDiff ℝ ∞ φ.leftFun) (hr : ContDiff ℝ ∞ φ.rightFun) :
    ∃ O : Set (F × G), IsOpen O ∧ φ.prodFun φ.pt ∈ O ∧
      ContDiffOn ℝ ∞ φ.implicitFunction.uncurry O := by
  let e := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
    φ.range_rightDeriv φ.isCompl_ker
  have hT : ContDiff ℝ ∞ φ.toOpenPartialHomeomorph := hl.prodMk hr
  obtain ⟨O, ho, hp, hs⟩ := HotSpots.smooth_local_inverse φ.toOpenPartialHomeomorph
    φ.pt_mem_toOpenPartialHomeomorph_source hT e φ.hasStrictFDerivAt.hasFDerivAt
  exact ⟨O, ho, hp, hs⟩

end ImplicitFunctionData

namespace ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {f : E × F → G} {u : E × F}

theorem exists_implicit_smooth_neighborhood (hf : ContDiff ℝ ∞ f)
    (hi : ((fderiv ℝ f u).comp (ContinuousLinearMap.inr ℝ E F)).IsInvertible) :
    ∃ O : Set E, IsOpen O ∧ u.1 ∈ O ∧
      ContDiffOn ℝ ∞ (hf.contDiffAt.implicitFunction (by simp) hi) O := by
  let φ := (hf.contDiffAt.hasStrictFDerivAt (by simp)).implicitFunctionDataOfProdDomain hi
  have hl : ContDiff ℝ ∞ φ.leftFun := hf
  have hr : ContDiff ℝ ∞ φ.rightFun := contDiff_fst
  obtain ⟨U, ho, hu, hs⟩ := φ.exists_smooth_neighborhood hl hr
  let L : E → G × E := fun x => (f u, x)
  have hL : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  refine ⟨L ⁻¹' U, ho.preimage hL.continuous, hu, ?_⟩
  intro x hx
  have hc := (hs.contDiffAt (ho.mem_nhds hx)).comp x hL.contDiffAt
  exact hc.snd.contDiffWithinAt

end ContDiff
