import HotSpots.Foundations.WingActualOrientedLimit
import HotSpots.Foundations.WingPointwiseDischarge
import HotSpots.Foundations.WingProfileUniqueness

/-! Choose the actual oriented core eigenfunction before either wing
parameter. All lengths therefore have the same core normalization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ContDiff

namespace HotSpots.Wing
open WeightedSobolev Cylinder

theorem actual_fixed_core_wing_families {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂ProbabilityTheory.gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b)
    (hstrong : (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    let hD := CoreParity.diffusion_pos hstrong
    ∀ᶠ n in atTop, ∀ hn : 0 < n,
      ∃ u : graph (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn),
        ‖scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u‖ = 1 ∧ IsFormEigenfunction (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n) u ∧
        weightedGraphReflection (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) (CoreParity.probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u = -u ∧
        (∀ᵐ z ∂volume.restrict (Cylinder.domain 4 (ball (0 : Space n) (2 * Real.sqrt n))),
          0 < scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u z) ∧
        (∀ᵐ z ∂volume.restrict (slab (-4) 0 (ball (0 : Space n) (2 * Real.sqrt n))),
          scalarMap (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u z < 0) ∧
        ∀ {c m : ℝ}, ∀ hc : 0 < c, ∀ hm : 0 < m,
          ∀ hM : (∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2),
          ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
            ConvexOn ℝ univ E ∧ ∃ he : (∀ z, E (reflection n z) = E z),
            (∀ z ∈ closure (CorePotential.core n),
              E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s) ∧
            (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
            ∃ F : ∀ ell : ℝ, graph (weight hc.le hm hM hn hE ell),
              OrientedLimit hc.le hm hM hn hE he (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) u F ∧
              Tendsto (firstValue hc.le hm hM hn hE) atTop (𝓝 (CoreMixed.coreValue hD.le (hψ.of_le (by simp)) hb β n)) := by
  let hD := CoreParity.diffusion_pos hstrong
  have hN : ∀ᶠ n : ℕ in atTop,
      5 * CoreParameter.K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [(CoreParity.core_spectral_discharge hD hψ hcompact hb β hβ hneg hstrong).2,
    hN] with n hcore hnN
  intro hn
  obtain ⟨hfirst, hdim, _, _, _, _, _, u, hnu, hu, hodd, hup, hum⟩ := hcore hn
  refine ⟨u, hnu, hu, hodd, hup, hum, ?_⟩
  intro c m hc hm hM
  obtain ⟨K, E, s, hE, hV, he, hA, hP⟩ := shifted_core_extension hψ hcompact β
    GaussianStatistics.baselineExcess hb hn hstrong hnN m
  have hs := shifted_wing_spectral_limit hc.le hm hM hn hE hD (hψ.of_le (by simp)) hb β
    hV he hA
    (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm hz)))
    hfirst hdim u hnu hu hodd
  obtain ⟨a, ha, hscale⟩ := CoreParity.shifted_core_density_scale hn hD (hψ.of_le (by simp)) hb β hA
  obtain ⟨F, hF⟩ := exists_oriented_limit hc.le hm hM hn hE he
    (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) ha hscale hV
    (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm hz)))
    (CoreParity.probability_symmetry hD (hψ.of_le (by simp)) hb β hn) u hs hnu hodd hup hum
  exact ⟨K, E, s, hE, hV, he, hA, hP, F, hF, hs.eigenvalues⟩

theorem exists_fixed_core_lipschitz
    {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z) (hV : ConvexOn ℝ univ E)
    {V : Weight (CorePotential.core n)} {u : graph V}
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    (hO : OrientedLimit hc hm hM hn hE he V u F) :
    ∃ (core : Space (n + 1) → ℝ) (Q : ℝ≥0),
      let M0 := maxOn (closure (CorePotential.core n)) (fun x => |core x|)
      0 < M0 ∧ ContinuousOn core (closure (CorePotential.core n)) ∧
      scalarMap V u =ᵐ[V.measure] core ∧
      LipschitzOnWith Q (fun x => core x / M0) (closure (CorePotential.core n)) ∧
      LipschitzOnWith Q (fun y => core (point n (4, y)) / M0)
        (closedBall (0 : Space n) (2 * Real.sqrt n)) := by
  obtain ⟨f, core, Q, hM0, hcont, hrep, hlim, hpoint, _g, _hgeq, _hg⟩ :=
    oriented_family_pointwise_normalization hc hm hM hn hE he hV F hO
  have hLip : LipschitzOnWith Q
      (fun x => core x / maxOn (closure (CorePotential.core n)) (fun x => |core x|))
      (closure (CorePotential.core n)) := by
    apply LipschitzAnalysis.lipschitzOn_of_tendstoUniformlyOn hlim
    filter_upwards [hpoint] with ell hp
    rcases hp with ⟨_hsimple, _hodd, _hpos, _hmax, _hM, _hone, _hc, _hr, _hgrad, hL⟩
    exact hL.mono (closure_mono (core_subset_domain hm))
  refine ⟨core, Q, hM0, hcont, hrep, hLip, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := hLip.dist_le_mul _ (core_point_mem_closure hn (x := 4) (by norm_num) hx)
    _ (core_point_mem_closure hn (x := 4) (by norm_num) hy)
  have hd : dist (point n (4, x)) (point n (4, y)) = dist x y := by
    rw [dist_eq_norm, ← map_sub]
    simp only [Prod.mk_sub_mk, sub_self]
    rw [WeakTransport.point_zero_norm, dist_eq_norm]
  rwa [hd] at h

end HotSpots.Wing
