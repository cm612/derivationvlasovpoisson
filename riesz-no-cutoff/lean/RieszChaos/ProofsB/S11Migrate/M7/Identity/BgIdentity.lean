module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.BgVelocity
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.BgPosition
public import RieszChaos.ProofsB.S3.GoodRowDefs

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Global continuity of the background derivative forcing in the offset,
from the chain-rule identity with the continuous `mathcalTs` of the forcing. -/
lemma continuous_m7BackgroundStepDeriv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i j : Fin N) (t : ℕ) (k : Fin N) (Z : Config N) :
    Continuous (fun r : ℝ =>
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z) := by
  classical
  have hT : 0 < T := hf.hT
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
  let rhs : ℝ → ℝ → Config N → Pos := fun σ q Z' =>
    m7BackgroundSuccRhs α χ row flow.Φ n σ N i j t k q Z'
  have hR : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => rhs p.2.1 p.1 p.2.2) := by
    simpa [rhs] using m7BackgroundSuccRhs_contDiff (f := f) hα hf flow hclamped hχ hrow n hN i j t k
  have hRs : ContDiff ℝ 1 (fun p : ℝ × Config N => rhs s p.1 p.2) := contDiff_fix_base hR s
  have hRZ : ContDiff ℝ 1 (fun p : ℝ × ℝ => rhs p.1 p.2 Z) := contDiff_fix_Z_swap hR Z
  have hEq : ∀ r : ℝ, m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z =
      mathcalTsGen α T N s r Z rhs := by
    intro r
    exact (m7BackgroundSuccRhs_ts_eq (f := f) hα hf flow hclamped hχ hrow n hN hsP
      i j t k r Z).symm
  rw [show (fun r : ℝ => m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z) =
      fun r => mathcalTsGen α T N s r Z rhs from funext hEq]
  unfold mathcalTsGen
  have h1 : Continuous (fun r : ℝ => phaseNewtonGen α N Z (rhs s r)) :=
    continuous_phaseNewtonGen_of_contDiff (G := fun r Z' => rhs s r Z') hRs
  have h2 : Continuous (fun r : ℝ =>
      derivWithin (fun σ' => rhs σ' r Z) (profileTimeInterval T) s) :=
    continuous_derivWithin_sigma (G := fun σ r => rhs σ r Z) hRZ huniq
  have h3 : Continuous (fun r : ℝ => deriv (fun r' => rhs s r' Z) r) :=
    continuous_deriv_fixed_r_of_contDiff hR s Z
  exact (h1.add h2).sub h3

/-- **Clamped background step identity**, unconditional in the configuration
and in the good event. -/
theorem m7BackgroundStepIdentity_clamped
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i j : Fin N) (Z : Config N) :
    M7BackgroundStepIdentity α T f χ row flow n s N i j Z := by
  have hN1 : 1 ≤ N := by omega
  refine ⟨?hcv, ?hvel, ?hpos⟩
  · intro t k hk
    rcases t with _ | t
    · exact m3_clamped_base_backgroundVariation_continuousOn (f := f) (χ := χ) (row := row)
        hf flow hclamped hrow hN hs n i j k Z
    · exact m3_clamped_backgroundVariation_succ_continuousOn_of_eqs
        (α := α) (T := T) (f := f) (χ := χ) (row := row) flow hrow hN hs n i j t k Z
        (fun u hu => m7BackgroundStep_velocity_eq (f := f) hα hf flow hclamped hχ hrow
          n hN1 hs i j t hk Z hu)
        (fun u hu => m7BackgroundStep_position_eq (f := f) hα hf flow hclamped hχ hrow
          n hN1 hs i j t hk Z hu)
        ((continuous_m7BackgroundStepDeriv (f := f) hα hf flow hclamped hχ hrow
          n hN1 hs i j t k Z).intervalIntegrable 0 (signH row N))
  · intro t k hk u hu
    exact m7BackgroundStep_velocity_eq (f := f) hα hf flow hclamped hχ hrow
      n hN1 hs i j t hk Z hu
  · intro t k hk u hu
    exact m7BackgroundStep_position_eq (f := f) hα hf flow hclamped hχ hrow
      n hN1 hs i j t hk Z hu

/-- Eventual uniform background identity on `PredictionGoodRow 1` in the exact
`hId` shape of `m7BackgroundSteps_eventually` (fixed `n`, all `i j`). -/
theorem m7BackgroundStepIdentity_eventually_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepIdentity α T f χ row flow n s N i j Z := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro s hs i j Z _hgood
  exact m7BackgroundStepIdentity_clamped hα hf flow hclamped hχ hrow n hN hs i j Z

/-- Uniform-in-`n`, uniform-in-flow clamped background identity in the exact
`i ≠ j` shape consumed by `m7BackgroundSteps_uniform_of_clamped_identity`. -/
theorem m7BackgroundStepIdentity_uniform_clamped
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z := by
  intro n hn flow hclamped
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro s hs i j _hij Z _hgood
  exact m7BackgroundStepIdentity_clamped hα hf flow hclamped hχ hrow n hN hs i j Z

end RieszChaos.ProofsB.S11Migrate.M7
