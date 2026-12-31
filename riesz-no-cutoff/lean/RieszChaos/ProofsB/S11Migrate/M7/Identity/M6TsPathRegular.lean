module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6PathSmooth
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsRegular
public import Mathlib.Analysis.Calculus.FDeriv.Pi

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal ContDiff InnerProductSpace
open RieszChaos
open RieszChaos.ProofsB.S10Corrected.M7Infra

namespace RieszChaos.ProofsB.S11Migrate.M7

/-- A family `A : σ → r → Config → E` that is jointly `C¹` in `(r, σ, Z)` is
`TsRegular` at every point with `σ = s ∈ profileTimeInterval T`. -/
lemma m6_tsRegular_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    (hT : 0 < T) (hs : s ∈ profileTimeInterval T)
    {A : ℝ → ℝ → Config N → E}
    (hA : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      A p.2.1 p.1 p.2.2)) :
    TsRegular T N s u Z A := by
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hs
  have hfix : ContDiff ℝ 1 (fun Z' : Config N => A s u Z') := by
    have hc : ContDiff ℝ 1 (fun Z' : Config N => (u, s, Z')) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    simpa [Function.comp_def] using hA.comp hc
  have hdiffZ : DifferentiableAt ℝ (fun Z' : Config N => A s u Z') Z :=
    (hfix.differentiable (by norm_num)) Z
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hupd : HasFDerivAt (Function.update Z j : Phase → Config N)
        (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ Phase))) (Z j) :=
      hasFDerivAt_update Z (Z j)
    have hdiffZ' : DifferentiableAt ℝ (fun Z' : Config N => A s u Z')
        (Function.update Z j (Z j)) := by
      simpa using hdiffZ
    exact (hdiffZ'.hasFDerivAt.comp (Z j) hupd).differentiableAt
  · have hcurve : HasDerivAt (fun σ : ℝ => (u, σ, Z))
        ((0 : ℝ), (1 : ℝ), (0 : Config N)) s :=
      (hasDerivAt_const s u).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s Z))
    have hcomp := (hA.differentiable (by norm_num) (u, s, Z)).hasFDerivAt.comp_hasDerivAt s hcurve
    have hfun : ((fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2) ∘
        (fun σ : ℝ => (u, σ, Z))) = fun σ : ℝ => A σ u Z := by
      funext σ
      rfl
    rw [hfun] at hcomp
    rw [hcomp.hasDerivWithinAt.derivWithin huniq]
    exact hcomp.hasDerivWithinAt
  · have hcurve : HasDerivAt (fun r : ℝ => (r, s, Z))
        ((1 : ℝ), (0 : ℝ), (0 : Config N)) u :=
      (hasDerivAt_id u).prodMk ((hasDerivAt_const u s).prodMk (hasDerivAt_const u Z))
    have hcomp := (hA.differentiable (by norm_num) (u, s, Z)).hasFDerivAt.comp_hasDerivAt u hcurve
    have hfun : ((fun p : ℝ × ℝ × Config N => A p.2.1 p.1 p.2.2) ∘
        (fun r : ℝ => (r, s, Z))) = fun r : ℝ => A s r Z := by
      funext r
      rfl
    rw [hfun] at hcomp
    rw [hcomp.deriv]
    exact hcomp

/-- `TsRegular` for every background iterate under `SgcPath` and clamped flow. -/
theorem m6_backgroundPath_tsRegular
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (t : ℕ) (k : Fin N)
    {s u : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config N) :
    TsRegular T N s u Z (fun σ r Z' =>
      backgroundPath α χ row flow.Φ n σ N i j t k r Z') :=
  m6_tsRegular_of_contDiff hf.hT hs
    (m6_moving_background_sgc hα hf flow hclamped hχ hrow n hN i j t k)

/-- `TsRegular` for every tested iterate under `SgcPath` and clamped flow. -/
theorem m6_testedPath_tsRegular
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N) (t : ℕ)
    {s u : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config N) :
    TsRegular T N s u Z (fun σ r Z' =>
      testedPath α χ row flow.Φ n σ N i j k t r Z') :=
  m6_tsRegular_of_contDiff hf.hT hs
    (m6_moving_tested_sgc hα hf flow hclamped hχ hrow n hN i j k t)

end RieszChaos.ProofsB.S11Migrate.M7
