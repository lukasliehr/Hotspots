import HotSpots.Definitions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open scoped ComplexConjugate
open Set Filter MeasureTheory

namespace HotSpots.PlaneWave

noncomputable def wave {d : ℕ} (ξ x : Space d) : ℂ :=
  Complex.exp (((inner ℝ ξ x : ℝ) : ℂ) * Complex.I)

noncomputable def cosine {d : ℕ} (ξ x : Space d) : ℝ := Real.cos (inner ℝ ξ x)

noncomputable def sine {d : ℕ} (ξ x : Space d) : ℝ := Real.sin (inner ℝ ξ x)

theorem cosine_continuous {d : ℕ} (ξ : Space d) : Continuous (cosine ξ) := by
  unfold cosine
  exact Real.continuous_cos.comp (innerSL ℝ ξ).continuous

theorem sine_continuous {d : ℕ} (ξ : Space d) : Continuous (sine ξ) := by
  unfold sine
  exact Real.continuous_sin.comp (innerSL ℝ ξ).continuous

theorem wave_eq_cosine_add_sine_mul_I {d : ℕ} (ξ x : Space d) :
    wave ξ x = (cosine ξ x : ℂ) + (sine ξ x : ℂ) * Complex.I := by
  simp [wave, cosine, sine, Complex.exp_ofReal_mul_I]

noncomputable def character {d : ℕ} (ξ : Space d) : Multiplicative (Space d) →* ℂ where
  toFun x := wave ξ x.toAdd
  map_one' := by
    change wave ξ 0 = 1
    simp [wave]
  map_mul' x y := by
    change wave ξ (x.toAdd + y.toAdd) = wave ξ x.toAdd * wave ξ y.toAdd
    simp [wave, inner_add_right, add_mul, Complex.exp_add]

theorem character_injective {d : ℕ} : Function.Injective (@character d) := by
  intro ξ η h
  by_contra hne
  let δ : Space d := ξ - η
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hq : inner ℝ δ δ ≠ 0 := inner_self_ne_zero.mpr hδ
  let x : Space d := (Real.pi / inner ℝ δ δ) • δ
  have hx := DFunLike.congr_fun h (Multiplicative.ofAdd x)
  change wave ξ x = wave η x at hx
  have hphase : inner ℝ ξ x - inner ℝ η x = Real.pi := by
    calc
      inner ℝ ξ x - inner ℝ η x = inner ℝ δ x := by simp [δ, inner_sub_left]
      _ = (Real.pi / inner ℝ δ δ) * inner ℝ δ δ := by
        simp [x, inner_smul_right]
      _ = Real.pi := div_mul_cancel₀ _ hq
  have hexp : Complex.exp (((Real.pi : ℂ)) * Complex.I) = 1 := by
    rw [← hphase]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    change Complex.exp (((inner ℝ ξ x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((inner ℝ η x : ℝ) : ℂ) * Complex.I) at hx
    rw [hx]
    exact div_self (Complex.exp_ne_zero _)
  rw [Complex.exp_pi_mul_I] at hexp
  norm_num at hexp

theorem wave_analytic {d : ℕ} (ξ : Space d) :
    AnalyticOnNhd ℝ (wave ξ) Set.univ := by
  intro x hx
  let L : Space d →L[ℝ] ℂ := (innerSL ℝ ξ).smulRight Complex.I
  have hi : AnalyticAt ℝ (L : Space d → ℂ) x := L.analyticAt x
  have he : AnalyticAt ℝ Complex.exp (L x) := analyticAt_cexp.restrictScalars
  change AnalyticAt ℝ
    (fun y : Space d => Complex.exp (((inner ℝ ξ y : ℝ) : ℂ) * Complex.I)) x
  simpa [L, Function.comp_def] using he.comp hi

theorem wave_continuous {d : ℕ} (ξ : Space d) : Continuous (wave ξ) :=
  (wave_analytic ξ).continuous

theorem wave_linearIndependent_global {d : ℕ} {ι : Type*}
    (ξ : ι → Space d) (hξ : Function.Injective ξ) :
    LinearIndependent ℂ (fun j => wave (ξ j)) := by
  have hc : LinearIndependent ℂ
      (fun j => ((character (ξ j) : Multiplicative (Space d) →* ℂ) :
        Multiplicative (Space d) → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative (Space d)) ℂ).comp
      (fun j => character (ξ j)) (character_injective.comp hξ)
  apply linearIndependent_iff'.2
  intro s g hsum i hi
  apply linearIndependent_iff'.1 hc s g
  · funext x
    have hx := congrFun hsum x.toAdd
    simpa [character] using hx
  · exact hi

theorem wave_linearIndependent_on_open {d : ℕ} {ι : Type*}
    (ξ : ι → Space d) (hξ : Function.Injective ξ)
    {D : Set (Space d)} (hDo : IsOpen D) (hDn : D.Nonempty) :
    LinearIndependent ℂ (fun j => fun x : D => wave (ξ j) x) := by
  have hg := wave_linearIndependent_global ξ hξ
  apply linearIndependent_iff'.2
  intro s g hsum i hi
  apply linearIndependent_iff'.1 hg s g
  · let F : Space d → ℂ := fun x => ∑ j ∈ s, g j * wave (ξ j) x
    obtain ⟨b, hb⟩ := hDn
    have hlocal : F =ᶠ[nhds b] 0 := by
      filter_upwards [hDo.mem_nhds hb] with x hx
      have heval := congrFun hsum (⟨x, hx⟩ : D)
      simpa [F, smul_eq_mul] using heval
    have hFa : AnalyticOnNhd ℝ F Set.univ := by
      have hj (j : ι) : AnalyticOnNhd ℝ
          (fun x : Space d => g j * wave (ξ j) x) Set.univ :=
        (analyticOnNhd_const : AnalyticOnNhd ℝ
          (fun _ : Space d => g j) Set.univ).mul (wave_analytic (ξ j))
      rw [show F = ∑ j ∈ s, (fun x : Space d => g j * wave (ξ j) x) by
        funext x
        simp [F]]
      exact s.analyticOnNhd_sum (fun j _ => hj j)
    have hzero : F = 0 := hFa.eq_of_eventuallyEq analyticOnNhd_const hlocal
    funext x
    have hx := congrFun hzero x
    simpa [F, smul_eq_mul] using hx
  · exact hi

theorem wave_ae_independent_on_open {d : ℕ} {ι : Type*}
    (ξ : ι → Space d) (hξ : Function.Injective ξ)
    {D : Set (Space d)} (hDo : IsOpen D) (hDn : D.Nonempty)
    (s : Finset ι) (g : ι → ℂ)
    (hzero : (fun x => ∑ j ∈ s, g j * wave (ξ j) x) =ᵐ[volume.restrict D] 0) :
    ∀ j ∈ s, g j = 0 := by
  let F : Space d → ℂ := fun x => ∑ j ∈ s, g j * wave (ξ j) x
  have hFc : Continuous F := by
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul (wave_continuous (ξ j))
  have hpoint : Set.EqOn F 0 D :=
    Measure.eqOn_open_of_ae_eq hzero hDo hFc.continuousOn continuous_const.continuousOn
  have hli := wave_linearIndependent_on_open ξ hξ hDo hDn
  apply linearIndependent_iff'.1 hli s g
  funext x
  have hx := hpoint x.property
  simpa [F, smul_eq_mul] using hx

theorem real_pair_ae_independent_on_open {d : ℕ} {ι : Type*}
    (ξ : ι → Space d) (hξ : Function.Injective ξ)
    {D : Set (Space d)} (hDo : IsOpen D) (hDn : D.Nonempty)
    (s : Finset ι) (a : ι → ℝ)
    (hcos : (fun x => ∑ j ∈ s, a j * cosine (ξ j) x) =ᵐ[volume.restrict D] 0)
    (hsin : (fun x => ∑ j ∈ s, a j * sine (ξ j) x) =ᵐ[volume.restrict D] 0) :
    ∀ j ∈ s, a j = 0 := by
  have hcomplex :
      (fun x => ∑ j ∈ s, (a j : ℂ) * wave (ξ j) x) =ᵐ[volume.restrict D] 0 := by
    filter_upwards [hcos, hsin] with x hcx hsx
    change (∑ j ∈ s, (a j : ℂ) * wave (ξ j) x) = (0 : ℂ)
    apply Complex.ext <;>
      simp [wave_eq_cosine_add_sine_mul_I, hcx, hsx]
  intro j hj
  have hz := wave_ae_independent_on_open ξ hξ hDo hDn s (fun k => (a k : ℂ)) hcomplex j hj
  exact_mod_cast hz

theorem cosine_memLp {d : ℕ} {D : Set (Space d)}
    (hDb : Bornology.IsBounded D) (ξ : Space d) :
    MemLp (cosine ξ) 2 (volume.restrict D) := by
  let _ : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hDb.measure_lt_top⟩
  apply MemLp.of_bound (cosine_continuous ξ).aestronglyMeasurable 1
  filter_upwards [] with x
  simpa [Real.norm_eq_abs, cosine] using Real.abs_cos_le_one (inner ℝ ξ x)

theorem sine_memLp {d : ℕ} {D : Set (Space d)}
    (hDb : Bornology.IsBounded D) (ξ : Space d) :
    MemLp (sine ξ) 2 (volume.restrict D) := by
  let _ : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hDb.measure_lt_top⟩
  apply MemLp.of_bound (sine_continuous ξ).aestronglyMeasurable 1
  filter_upwards [] with x
  simpa [Real.norm_eq_abs, sine] using Real.abs_sin_le_one (inner ℝ ξ x)

noncomputable def realPairLp {d : ℕ} (D : Set (Space d))
    (hDb : Bornology.IsBounded D) (ξ : Space d) :
    Lp ℝ 2 (volume.restrict D) × Lp ℝ 2 (volume.restrict D) :=
  ((cosine_memLp hDb ξ).toLp (cosine ξ),
    (sine_memLp hDb ξ).toLp (sine ξ))

theorem coe_finsetSum_toLp_ae {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {p : ENNReal}
    (s : Finset ι) (a : ι → ℝ) (f : ι → α → E)
    (hf : ∀ j, MemLp (f j) p μ) :
    (fun x => (∑ j ∈ s, a j • (hf j).toLp (f j) : Lp E p μ) x) =ᵐ[μ]
      (fun x => ∑ j ∈ s, a j • f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E p μ] with x hx
      simpa using hx
  | @insert j s hjs ih =>
      simp_rw [Finset.sum_insert hjs]
      filter_upwards [Lp.coeFn_add (a j • (hf j).toLp (f j))
          (∑ k ∈ s, a k • (hf k).toLp (f k)),
        Lp.coeFn_smul (a j) ((hf j).toLp (f j)),
        (hf j).coeFn_toLp, ih] with x hadd hsmul hto hind
      simp only [Pi.smul_apply] at hsmul ⊢
      rw [hadd]
      simp only [Pi.add_apply]
      rw [hsmul, hto, hind]

theorem realPairLp_linearIndependent {d : ℕ} {ι : Type*}
    (ξ : ι → Space d) (hξ : Function.Injective ξ)
    {D : Set (Space d)} (hDo : IsOpen D) (hDn : D.Nonempty)
    (hDb : Bornology.IsBounded D) :
    LinearIndependent ℝ (fun j => realPairLp D hDb (ξ j)) := by
  apply linearIndependent_iff'.2
  intro s a hsum j hj
  let fstL : (Lp ℝ 2 (volume.restrict D) × Lp ℝ 2 (volume.restrict D)) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict D) := LinearMap.fst ℝ _ _
  let sndL : (Lp ℝ 2 (volume.restrict D) × Lp ℝ 2 (volume.restrict D)) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict D) := LinearMap.snd ℝ _ _
  have hfst : (∑ k ∈ s, a k • (realPairLp D hDb (ξ k)).1) = 0 := by
    simpa [fstL] using congrArg fstL hsum
  have hsnd : (∑ k ∈ s, a k • (realPairLp D hDb (ξ k)).2) = 0 := by
    simpa [sndL] using congrArg sndL hsum
  have hcos_to :
      (fun x => (∑ k ∈ s, a k • (cosine_memLp hDb (ξ k)).toLp (cosine (ξ k)) :
        Lp ℝ 2 (volume.restrict D)) x) =ᵐ[volume.restrict D]
        (fun x => ∑ k ∈ s, a k * cosine (ξ k) x) := by
    simpa [smul_eq_mul] using coe_finsetSum_toLp_ae s a (fun k => cosine (ξ k))
      (fun k => cosine_memLp hDb (ξ k))
  have hsin_to :
      (fun x => (∑ k ∈ s, a k • (sine_memLp hDb (ξ k)).toLp (sine (ξ k)) :
        Lp ℝ 2 (volume.restrict D)) x) =ᵐ[volume.restrict D]
        (fun x => ∑ k ∈ s, a k * sine (ξ k) x) := by
    simpa [smul_eq_mul] using coe_finsetSum_toLp_ae s a (fun k => sine (ξ k))
      (fun k => sine_memLp hDb (ξ k))
  have hcos_zero :
      (fun x => ∑ k ∈ s, a k * cosine (ξ k) x) =ᵐ[volume.restrict D] 0 := by
    apply hcos_to.symm.trans
    rw [show (∑ k ∈ s, a k • (cosine_memLp hDb (ξ k)).toLp (cosine (ξ k)) :
        Lp ℝ 2 (volume.restrict D)) = 0 by simpa [realPairLp] using hfst]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
  have hsin_zero :
      (fun x => ∑ k ∈ s, a k * sine (ξ k) x) =ᵐ[volume.restrict D] 0 := by
    apply hsin_to.symm.trans
    rw [show (∑ k ∈ s, a k • (sine_memLp hDb (ξ k)).toLp (sine (ξ k)) :
        Lp ℝ 2 (volume.restrict D)) = 0 by simpa [realPairLp] using hsnd]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
  exact real_pair_ae_independent_on_open ξ hξ hDo hDn s a hcos_zero hsin_zero j hj

end HotSpots.PlaneWave
