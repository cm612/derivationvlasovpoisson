module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.ClampedBridge
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.ClampedOffset
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3EndpointCore
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3BaseContinuation
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3EndpointZeroValues
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3EndpointReduction
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6PathSmooth
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsRegular
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsLinear
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsIntegralUpdate
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.ParametricOpen
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-! ## Generic parametric interval-integral calculus -/

lemma hasFDerivAt_intervalIntegral_contDiff
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : X → ℝ → E}
    (hH : ContDiff ℝ 1 (fun p : X × ℝ => H p.1 p.2)) (u : ℝ) (x0 : X) :
    HasFDerivAt (fun x : X => ∫ q in (0 : ℝ)..u, H x q)
      (∫ q in (0 : ℝ)..u, fderiv ℝ (fun x => H x q) x0) x0 := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry H) (Set.univ ×ˢ Set.uIcc (0 : ℝ) u) := by
    have heq : Function.uncurry H = fun p : X × ℝ => H p.1 p.2 := rfl
    rw [heq]
    exact hH.contDiffOn.mono (Set.subset_univ _)
  exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := H) (x₀ := x0) (u := Set.univ) (a := (0 : ℝ)) (b := u)
    (Filter.univ_mem) hF

lemma contDiff_update_phase' {N : ℕ} (Z : Config N) (k : Fin N) :
    ContDiff ℝ 1 (fun z : Phase => Function.update Z k z) := by
  let L : Phase →L[ℝ] Config N :=
    ContinuousLinearMap.pi (Pi.single k (ContinuousLinearMap.id ℝ Phase))
  have hfun : (fun z : Phase => Function.update Z k z) =
      fun z : Phase => Function.update Z k (0 : Phase) + L z := by
    funext z
    funext j
    by_cases hj : j = k
    · subst hj; simp [L]
    · simp [Function.update, hj, L]
  rw [hfun]
  exact contDiff_const.add L.contDiff

lemma continuous_fderiv_slice_right'
    {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {G : E × F → H} (hG : ContDiff ℝ 1 G) (y0 : F) :
    Continuous (fun x : E => fderiv ℝ (fun y : F => G (x, y)) y0) := by
  have hfd : Continuous (fun x : E => fderiv ℝ G (x, y0)) :=
    (hG.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const)
  have hcomp : Continuous (fun x : E =>
      (fderiv ℝ G (x, y0)).comp (ContinuousLinearMap.inr ℝ E F)) :=
    hfd.clm_comp_const (ContinuousLinearMap.inr ℝ E F)
  refine hcomp.congr (fun x => ?_)
  have hcur : HasFDerivAt (fun y : F => (x, y)) (ContinuousLinearMap.inr ℝ E F) y0 :=
    (hasFDerivAt_const x y0).prodMk (hasFDerivAt_id y0)
  have hslice := ((hG.differentiable (by norm_num) (x, y0)).hasFDerivAt).comp y0 hcur
  exact hslice.fderiv.symm

lemma hasFDerivAt_intervalIntegral_mark
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {G : ℝ → Config N → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × Config N => G p.1 p.2))
    (u : ℝ) (j : Fin N) (Z : Config N) :
    HasFDerivAt (fun z : Phase => ∫ q in (0 : ℝ)..u, G q (Function.update Z j z))
      (∫ q in (0 : ℝ)..u,
        fderiv ℝ (fun z : Phase => G q (Function.update Z j z)) (Z j)) (Z j) := by
  let H : Phase → ℝ → E := fun x q => G q (Function.update Z j x)
  have hmap : ContDiff ℝ 1 (fun p : Phase × ℝ => (p.2, Function.update Z j p.1)) :=
    contDiff_snd.prodMk ((contDiff_update_phase' Z j).comp contDiff_fst)
  have hH : ContDiff ℝ 1 (fun p : Phase × ℝ => H p.1 p.2) := by
    simpa [Function.comp_def, H] using hG.comp hmap
  exact hasFDerivAt_intervalIntegral_contDiff hH u (Z j)

lemma fderiv_slice_left_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℝ → E} (hG : ContDiff ℝ 1 G) (s q : ℝ) :
    fderiv ℝ (fun σ => G (σ, q)) s =
      (fderiv ℝ G (s, q)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
  have hcur : HasFDerivAt (fun σ : ℝ => (σ, q)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const q s)
  have h := ((hG.differentiable (by norm_num) (s, q)).hasFDerivAt).comp s hcur
  simpa [Function.comp_def] using h.fderiv

lemma continuous_fderiv_slice_left'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℝ → E} (hG : ContDiff ℝ 1 G) (s : ℝ) :
    Continuous (fun q : ℝ => fderiv ℝ (fun σ : ℝ => G (σ, q)) s) := by
  have hfd : Continuous (fun q : ℝ => fderiv ℝ G (s, q)) :=
    (hG.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)
  have hcomp : Continuous (fun q : ℝ =>
      (fderiv ℝ G (s, q)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
    hfd.clm_comp_const (ContinuousLinearMap.inl ℝ ℝ ℝ)
  refine hcomp.congr (fun q => ?_)
  exact (fderiv_slice_left_eq hG s q).symm

lemma continuous_fderiv_mark
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {G : ℝ → Config N → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × Config N => G p.1 p.2))
    (k : Fin N) (Z : Config N) :
    Continuous (fun q : ℝ =>
      fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k)) := by
  let G2 : ℝ × Phase → E := fun p => G p.1 (Function.update Z k p.2)
  have hmap : ContDiff ℝ 1 (fun p : ℝ × Phase => (p.1, Function.update Z k p.2)) :=
    contDiff_fst.prodMk ((contDiff_update_phase' Z k).comp contDiff_snd)
  have hG2 : ContDiff ℝ 1 G2 := by
    simpa [Function.comp_def, G2] using hG.comp hmap
  simpa [G2] using continuous_fderiv_slice_right' (G := G2) hG2 (Z k)

lemma intervalIntegrable_fderiv_mark
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {G : ℝ → Config N → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × Config N => G p.1 p.2))
    (u : ℝ) (k : Fin N) (Z : Config N) :
    IntervalIntegrable (fun q : ℝ =>
      fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k)) volume (0 : ℝ) u :=
  (continuous_fderiv_mark hG k Z).intervalIntegrable 0 u

lemma phaseNewtonGen_intervalIntegral_comm_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {N : ℕ} {Z : Config N}
    {G : ℝ → Config N → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × Config N => G p.1 p.2))
    (u : ℝ) :
    phaseNewtonGen α N Z (fun Z' => ∫ q in (0 : ℝ)..u, G q Z') =
      ∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z (G q) := by
  classical
  have hFk : ∀ k : Fin N,
      HasFDerivAt (fun z : Phase => ∫ q in (0 : ℝ)..u, G q (Function.update Z k z))
        (∫ q in (0 : ℝ)..u,
          fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k)) (Z k) :=
    fun k => hasFDerivAt_intervalIntegral_mark hG u k Z
  have hint : ∀ k : Fin N,
      IntervalIntegrable (fun q : ℝ =>
        fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k)) volume (0 : ℝ) u :=
    fun k => intervalIntegrable_fderiv_mark hG u k Z
  have hLHS : phaseNewtonGen α N Z (fun Z' => ∫ q in (0 : ℝ)..u, G q Z') =
      ∑ k : Fin N, ∫ q in (0 : ℝ)..u,
        (fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k))
          (velocity (Z k), newtonAccel α N Z k) := by
    unfold phaseNewtonGen
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [(hFk k).fderiv]
    exact ContinuousLinearMap.intervalIntegral_apply (hint k) _
  have htermcont : ∀ k : Fin N, Continuous (fun q : ℝ =>
      (fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k)) := by
    intro k
    exact ((ContinuousLinearMap.apply ℝ E (velocity (Z k), newtonAccel α N Z k)).continuous).comp
      (continuous_fderiv_mark hG k Z)
  have htermint : ∀ k : Fin N, IntervalIntegrable (fun q : ℝ =>
      (fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k))
        (velocity (Z k), newtonAccel α N Z k)) volume (0 : ℝ) u :=
    fun k => (htermcont k).intervalIntegrable 0 u
  have hRHS : (∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z (G q)) =
      ∑ k : Fin N, ∫ q in (0 : ℝ)..u,
        (fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k))
          (velocity (Z k), newtonAccel α N Z k) := by
    have hfun : (fun q : ℝ => phaseNewtonGen α N Z (G q)) =
        fun q => ∑ k : Fin N,
          (fderiv ℝ (fun z : Phase => G q (Function.update Z k z)) (Z k))
            (velocity (Z k), newtonAccel α N Z k) := by
      funext q; rfl
    rw [hfun, intervalIntegral.integral_finsetSum]
    intro k _
    exact htermint k
  rw [hLHS, hRHS]

lemma hasDerivAt_intervalIntegral_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2)) (u s : ℝ) :
    HasDerivAt (fun σ => ∫ q in (0 : ℝ)..u, G σ q)
      (∫ q in (0 : ℝ)..u, deriv (fun σ => G σ q) s) s := by
  have hF := hasFDerivAt_intervalIntegral_contDiff (X := ℝ) (E := E)
    (H := G) hG u s
  have hD := hF.hasDerivAt
  refine hD.congr_deriv ?_
  have hcont : Continuous (fun q : ℝ => fderiv ℝ (fun σ : ℝ => G σ q) s) :=
    continuous_fderiv_slice_left' (G := fun p : ℝ × ℝ => G p.1 p.2) hG s
  have hint : IntervalIntegrable (fun q : ℝ => fderiv ℝ (fun σ : ℝ => G σ q) s)
      volume (0 : ℝ) u := hcont.intervalIntegrable 0 u
  rw [ContinuousLinearMap.intervalIntegral_apply hint (1 : ℝ)]
  refine intervalIntegral.integral_congr (fun q _hq => ?_)
  exact fderiv_apply_one_eq_deriv

lemma hasDerivWithinAt_intervalIntegral_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {T s u : ℝ}
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2))
    (_hs : s ∈ profileTimeInterval T)
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s) :
    HasDerivWithinAt (fun σ => ∫ q in (0 : ℝ)..u, G σ q)
      (∫ q in (0 : ℝ)..u,
        derivWithin (fun σ' => G σ' q) (profileTimeInterval T) s)
      (profileTimeInterval T) s := by
  have hD := hasDerivAt_intervalIntegral_contDiff hG u s
  have hW := hD.hasDerivWithinAt (s := profileTimeInterval T)
  have hEqint : (∫ q in (0 : ℝ)..u, deriv (fun σ => G σ q) s) =
      ∫ q in (0 : ℝ)..u, derivWithin (fun σ' => G σ' q) (profileTimeInterval T) s := by
    refine intervalIntegral.integral_congr (fun q _hq => ?_)
    have hfix : ContDiff ℝ 1 (fun σ : ℝ => G σ q) := by
      have hmap : ContDiff ℝ 1 (fun σ : ℝ => (σ, q)) :=
        contDiff_id.prodMk contDiff_const
      simpa [Function.comp_def] using hG.comp hmap
    have hq : HasDerivAt (fun σ' : ℝ => G σ' q) (deriv (fun σ' : ℝ => G σ' q) s) s :=
      (hfix.differentiable (by norm_num) s).hasDerivAt
    exact ((hq.hasDerivWithinAt (s := profileTimeInterval T)).derivWithin huniq).symm
  rw [← hEqint]
  exact hW

lemma hasDerivAt_fixed_r_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {A : ℝ → ℝ → Config N → E}
    (hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2))
    (s r : ℝ) (Z : Config N) :
    HasDerivAt (fun r' => A s r' Z) (deriv (fun r' => A s r' Z) r) r := by
  have hcurve : HasDerivAt (fun r' : ℝ => (r', s, Z)) ((1 : ℝ), (0 : ℝ), (0 : Config N)) r :=
    (hasDerivAt_id r).prodMk ((hasDerivAt_const r s).prodMk (hasDerivAt_const r Z))
  have hcomp := (hA.differentiable (by norm_num) (r, s, Z)).hasFDerivAt.comp_hasDerivAt r hcurve
  have hfun : ((fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2) ∘
      (fun r' : ℝ => (r', s, Z))) = fun r' => A s r' Z := rfl
  rw [hfun] at hcomp
  rw [hcomp.deriv]
  exact hcomp

lemma continuous_fixed_r_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {A : ℝ → ℝ → Config N → E}
    (hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2))
    (s : ℝ) (Z : Config N) :
    Continuous (fun r : ℝ => A s r Z) :=
  continuous_iff_continuousAt.mpr
    (fun r => (hasDerivAt_fixed_r_of_contDiff hA s r Z).continuousAt)

lemma continuous_deriv_fixed_r_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {A : ℝ → ℝ → Config N → E}
    (hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2))
    (s : ℝ) (Z : Config N) :
    Continuous (fun r : ℝ => deriv (fun r' => A s r' Z) r) := by
  have hfd : Continuous (fun r : ℝ => fderiv ℝ
      (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2) (r, s, Z)) :=
    (hA.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have happ : Continuous (fun r : ℝ => fderiv ℝ
      (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2) (r, s, Z)
        ((1 : ℝ), (0 : ℝ), (0 : Config N))) :=
    ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ), (0 : Config N))).continuous).comp hfd
  refine happ.congr (fun r => ?_)
  have hcurve : HasDerivAt (fun r' : ℝ => (r', s, Z)) ((1 : ℝ), (0 : ℝ), (0 : Config N)) r :=
    (hasDerivAt_id r).prodMk ((hasDerivAt_const r s).prodMk (hasDerivAt_const r Z))
  have hcomp := (hA.differentiable (by norm_num) (r, s, Z)).hasFDerivAt.comp_hasDerivAt r hcurve
  have hfun : ((fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2) ∘
      (fun r' : ℝ => (r', s, Z))) = fun r' => A s r' Z := rfl
  rw [hfun] at hcomp
  exact hcomp.deriv.symm

lemma continuous_phaseNewtonGen_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {N : ℕ} {Z : Config N}
    {G : ℝ → Config N → E}
    (hG : ContDiff ℝ 1 (fun p : ℝ × Config N => G p.1 p.2)) :
    Continuous (fun q : ℝ => phaseNewtonGen α N Z (G q)) := by
  classical
  unfold phaseNewtonGen
  refine continuous_finsetSum _ (fun k _ => ?_)
  exact ((ContinuousLinearMap.apply ℝ E (velocity (Z k), newtonAccel α N Z k)).continuous).comp
    (continuous_fderiv_mark hG k Z)

lemma hasDerivAt_intervalIntegral_right_of_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hcont : Continuous f) (u : ℝ) :
    HasDerivAt (fun v => ∫ q in (0 : ℝ)..v, f q) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-! ## Restricted `ContDiff` helpers for `A σ r Z`-shaped families -/

lemma contDiff_fix_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {A : ℝ → ℝ → Config N → E}
    (hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2)) (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × Config N => A s p.1 p.2) := by
  have hmap : ContDiff ℝ 1 (fun p : ℝ × Config N => (p.1, s, p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  simpa [Function.comp_def] using hA.comp hmap

lemma contDiff_fix_Z_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {A : ℝ → ℝ → Config N → E}
    (hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2))
    (Z : Config N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => A p.1 p.2 Z) := by
  have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.2, p.1, Z)) :=
    contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
  simpa [Function.comp_def] using hA.comp hmap

lemma continuous_derivWithin_sigma
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {S : Set ℝ} {s : ℝ}
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2))
    (huniq : UniqueDiffWithinAt ℝ S s) :
    Continuous (fun q : ℝ => derivWithin (fun σ => G σ q) S s) := by
  have hclm : Continuous (fun q : ℝ => fderiv ℝ (fun σ : ℝ => G σ q) s) :=
    continuous_fderiv_slice_left' (G := fun p : ℝ × ℝ => G p.1 p.2) hG s
  have happ : Continuous (fun q : ℝ => (fderiv ℝ (fun σ : ℝ => G σ q) s) (1 : ℝ)) :=
    ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous).comp hclm
  refine happ.congr (fun q => ?_)
  have hfix : ContDiff ℝ 1 (fun σ : ℝ => G σ q) := by
    have hmap : ContDiff ℝ 1 (fun σ : ℝ => (σ, q)) := contDiff_id.prodMk contDiff_const
    simpa [Function.comp_def] using hG.comp hmap
  have hq : HasDerivAt (fun σ : ℝ => G σ q) (deriv (fun σ : ℝ => G σ q) s) s :=
    (hfix.differentiable (by norm_num) s).hasDerivAt
  rw [fderiv_apply_one_eq_deriv]
  exact ((hq.hasDerivWithinAt (s := S)).derivWithin huniq).symm

end RieszChaos.ProofsB.S11Migrate.M7
