import HotSpots.Barrel.RadialSpectrum.BarrelProfileSlab

/-! Weighted L2 convergence of g, A, and B closes their actual weak
derivative identities on every cylinder bounded away from radius zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HotSpots.Barrel

def profileAxialInclusion (k : ℕ) : ℝ →L[ℝ] Space (k + 1) :=
  (Cylinder.point k).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ (Space k))

variable {k : ℕ} {μ : Measure (Space k × ℝ)}

def profileGradientClass (A : Lp (Space k) 2 μ) (B : Lp ℝ 2 μ) : Lp (Space (k + 1)) 2 μ :=
  (Cylinder.transverseLift k).compLpL 2 μ A + (profileAxialInclusion k).compLpL 2 μ B

theorem profileGradientClass_ae (A : Lp (Space k) 2 μ) (B : Lp ℝ 2 μ) :
    profileGradientClass A B =ᵐ[μ] (fun q => Cylinder.point k (B q, A q)) := by
  filter_upwards [Lp.coeFn_add ((Cylinder.transverseLift k).compLpL 2 μ A)
    ((profileAxialInclusion k).compLpL 2 μ B),
    (Cylinder.transverseLift k).coeFn_compLpL A, (profileAxialInclusion k).coeFn_compLpL B] with q hq hA hB
  change ((Cylinder.transverseLift k).compLpL 2 μ A + (profileAxialInclusion k).compLpL 2 μ B) q = _
  rw [hq, Pi.add_apply, hA, hB]
  change Cylinder.point k (0, A q) + Cylinder.point k (B q, 0) = _
  rw [← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]

theorem profileGradientClass_tendsto {ι : Type*} {l : Filter ι}
    {As : ι → Lp (Space k) 2 μ} {Bs : ι → Lp ℝ 2 μ} {A : Lp (Space k) 2 μ} {B : Lp ℝ 2 μ}
    (hA : Tendsto As l (𝓝 A)) (hB : Tendsto Bs l (𝓝 B)) :
    Tendsto (fun i => profileGradientClass (As i) (Bs i)) l (𝓝 (profileGradientClass A B)) :=
  (((Cylinder.transverseLift k).compLpL 2 μ).continuous.tendsto A |>.comp hA).add
    (((profileAxialInclusion k).compLpL 2 μ).continuous.tendsto B |>.comp hB)

variable {p : ℕ} [NeZero p] {D : Set (Space k)} (V : WeightedSobolev.Weight D)
  (hp : 0 < p) {ε : ℝ} (hε : 0 < ε)

theorem profileSlabGradient_ae (A : Lp (Space k) 2 (V.measure.prod (beta p)))
    (B : Lp ℝ 2 (V.measure.prod (beta p))) :
    profileSlabRestriction V hp hε (Space (k + 1)) (profileGradientClass A B) =ᵐ[
      volume.restrict (Cylinder.slab ε 1 D)] profileGradient A B :=
  profileSlabRestriction_of_representative V hp hε _ _ (profileGradientClass_ae A B)

include hp hε in
theorem profile_hasWeakPartials_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {gs : ι → Lp ℝ 2 (V.measure.prod (beta p))}
    {As : ι → Lp (Space k) 2 (V.measure.prod (beta p))}
    {Bs : ι → Lp ℝ 2 (V.measure.prod (beta p))}
    {g : Lp ℝ 2 (V.measure.prod (beta p))} {A : Lp (Space k) 2 (V.measure.prod (beta p))}
    {B : Lp ℝ 2 (V.measure.prod (beta p))}
    (hg : Tendsto gs l (𝓝 g)) (hA : Tendsto As l (𝓝 A)) (hB : Tendsto Bs l (𝓝 B))
    (hseq : ∀ i, HasH1Gradient (Cylinder.slab ε 1 D)
      (fun z => gs i (profileCoordinates k z)) (profileGradient (As i) (Bs i))) :
    HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B) := by
  let r := profileSlabRestriction V hp hε ℝ
  let t := profileSlabRestriction V hp hε (Space (k + 1))
  let z : Sobolev.Ambient (Cylinder.slab ε 1 D) := WithLp.toLp 2 (r g, t (profileGradientClass A B))
  have ht : Tendsto (fun i => WithLp.toLp 2 (r (gs i), t (profileGradientClass (As i) (Bs i)))) l (𝓝 z) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp
      ((r.continuous.tendsto g |>.comp hg).prodMk_nhds
        (t.continuous.tendsto _ |>.comp (profileGradientClass_tendsto hA hB)))
  have hz : z ∈ Sobolev.graph (Cylinder.slab ε 1 D) :=
    (Sobolev.graph_isClosed _).mem_of_tendsto ht (Eventually.of_forall fun i =>
      (Sobolev.mem_graph_iff _).mpr ((hseq i).congr
        (profileSlabRestriction_ae V hp hε ℝ (gs i)).symm
        (profileSlabGradient_ae V hp hε (As i) (Bs i)).symm))
  exact ((Sobolev.mem_graph_iff z).mp hz).congr
    (profileSlabRestriction_ae V hp hε ℝ g) (profileSlabGradient_ae V hp hε A B)

include hp hε in
theorem profile_hasWeakPartials_of_tendsto_measure (ν : Measure (Space k)) (hν : V.measure = ν)
    {ι : Type*} {l : Filter ι} [NeBot l]
    {gs : ι → Lp ℝ 2 (ν.prod (beta p))} {As : ι → Lp (Space k) 2 (ν.prod (beta p))}
    {Bs : ι → Lp ℝ 2 (ν.prod (beta p))} {g : Lp ℝ 2 (ν.prod (beta p))}
    {A : Lp (Space k) 2 (ν.prod (beta p))} {B : Lp ℝ 2 (ν.prod (beta p))}
    (hg : Tendsto gs l (𝓝 g)) (hA : Tendsto As l (𝓝 A)) (hB : Tendsto Bs l (𝓝 B))
    (hseq : ∀ i, HasH1Gradient (Cylinder.slab ε 1 D)
      (fun z => gs i (profileCoordinates k z)) (profileGradient (As i) (Bs i))) :
    HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B) := by
  subst ν
  exact profile_hasWeakPartials_of_tendsto V hp hε hg hA hB hseq

end HotSpots.Barrel
