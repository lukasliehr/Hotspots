import HotSpots.Core.Potential.CorePotentialConvexity

/-! Lipschitz regularity, symmetry, and the genuine open neighborhood of the closed core. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal

namespace HotSpots.CorePotential

variable {n : ℕ}

theorem signed_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b D ε : ℝ) :
    ContDiff ℝ 1 (signed (n := n) ψ β d b D ε) := by
  have ha : ContDiff ℝ 1 (fun p : ℝ × Space n => CoreParameter.parameter ψ β d b p.2) :=
    (CoreParameter.contDiff hψ β d b).comp contDiff_snd
  have hy : ContDiff ℝ 1 (fun p : ℝ × Space n => ‖p.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  unfold signed
  fun_prop

theorem signed_lipschitzOn {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d b D ε : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (signed ψ β d b D ε) (productDomain n) := by
  let S : Set (ℝ × Space n) := Icc (-5 : ℝ) 5 ×ˢ closedBall 0 (3 * Real.sqrt n)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hv : Convex ℝ S := (convex_Icc (-5 : ℝ) 5).prod (convex_closedBall 0 _)
  obtain ⟨K, hK⟩ := (signed_contDiff hψ β d b D ε).contDiffOn.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨K, hK.mono ?_⟩
  intro p hp
  exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ball_subset_closedBall hp.2⟩

theorem product_lipschitzOn {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d : ℝ)
    {b : ℝ} (hb : 2 ≤ b) (D : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (productPotential ψ β d b D) (productDomain n) := by
  obtain ⟨Kpos, hpos⟩ := signed_lipschitzOn (n := n) hψ β d b D 1
  obtain ⟨Kneg, hneg⟩ := signed_lipschitzOn (n := n) hψ β d b D (-1)
  refine ⟨max Kpos Kneg, lipschitzOnWith_iff_restrict.mpr ?_⟩
  have h := hpos.to_restrict.max hneg.to_restrict
  have he : (fun p : productDomain n => productPotential ψ β d b D p.val) =
      (fun p : productDomain n => max (signed ψ β d b D 1 p.val) (signed ψ β d b D (-1) p.val)) := by
    funext p
    exact productPotential_eq_max ψ β d hb D p.val
  change LipschitzWith (max Kpos Kneg) (fun p : productDomain n => productPotential ψ β d b D p.val)
  rw [he]
  exact h

theorem lipschitzOn {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (β d : ℝ)
    {b : ℝ} (hb : 2 ≤ b) (D : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (potential ψ β d b D) (neighborhood n) := by
  obtain ⟨K, hK⟩ := product_lipschitzOn (n := n) hψ β d hb D
  refine ⟨K * ‖(Cylinder.coordinate n).toContinuousLinearMap‖₊, ?_⟩
  exact hK.comp (Cylinder.coordinate n).lipschitz.lipschitzOnWith (fun _ hz => hz)

theorem product_even (ψ : ℝ → ℝ) (β d b D x : ℝ) (y : Space n) :
    productPotential ψ β d b D (-x, y) = productPotential ψ β d b D (x, y) := by
  simp only [productPotential, abs_neg, neg_sq]

theorem even (ψ : ℝ → ℝ) (β d b D x : ℝ) (y : Space n) :
    potential ψ β d b D (Cylinder.point n (-x, y)) =
      potential ψ β d b D (Cylinder.point n (x, y)) := by
  simpa only [potential, Cylinder.coordinate_point] using product_even ψ β d b D x y

def core (n : ℕ) : Set (Space (n + 1)) :=
  Cylinder.slab (-4) 4 (ball 0 (2 * Real.sqrt n))

theorem neighborhood_open (n : ℕ) : IsOpen (neighborhood n) := Cylinder.slab_open isOpen_ball

theorem neighborhood_convex (n : ℕ) : Convex ℝ (neighborhood n) :=
  Cylinder.slab_convex (convex_ball 0 _)

theorem closure_core_subset_neighborhood {n : ℕ} (hn : 0 < n) :
    closure (core n) ⊆ neighborhood n := by
  let S : Set (Space (n + 1)) :=
    Cylinder.coordinate n ⁻¹' (Icc (-4 : ℝ) 4 ×ˢ closedBall (0 : Space n) (2 * Real.sqrt n))
  have hS : IsClosed S := (isClosed_Icc.prod isClosed_closedBall).preimage (Cylinder.coordinate n).continuous
  have hsub : core n ⊆ S := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ball_subset_closedBall hz.2⟩
  have hc := closure_minimal hsub hS
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  intro z hz
  have h := hc hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [h.1.1]
  · linarith [h.1.2]
  · apply mem_ball_zero_iff.mpr
    have hy := mem_closedBall_zero_iff.mp h.2
    linarith

theorem core_contract {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b) (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) :
    IsOpen (neighborhood n) ∧ Convex ℝ (neighborhood n) ∧
    closure (core n) ⊆ neighborhood n ∧
    ConvexOn ℝ (neighborhood n) (potential ψ β d b D) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K (potential ψ β d b D) (neighborhood n)) ∧
    (∀ x : ℝ, ∀ y : Space n, potential ψ β d b D (Cylinder.point n (-x, y)) =
      potential ψ β d b D (Cylinder.point n (x, y))) := by
  exact ⟨neighborhood_open n, neighborhood_convex n, closure_core_subset_neighborhood hn,
    convex hψ hc β d hb hn hD.le hN, lipschitzOn (hψ.of_le (by decide)) β d hb D,
    even ψ β d b D⟩

end HotSpots.CorePotential
