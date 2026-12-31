module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.BgSucc
public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6TsPathRegular

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S10Corrected.M7Infra

/-- **Background position identity.** -/
theorem m7BackgroundStep_position_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i j : Fin N) (t : ℕ) {k : Fin N} (hk : k ∈ predictionIndexSet i j)
    (Z : Config N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
      ∫ r in (0 : ℝ)..u,
        velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z) := by
  classical
  have hN1 : 1 ≤ N := hN
  have hT : 0 < T := hf.hT
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
  let rhs : ℝ → ℝ → Config N → Pos := fun σ q Z' =>
    m7BackgroundSuccRhs α χ row flow.Φ n σ N i j t k q Z'
  let Pfun : ℝ → ℝ → Config N → Phase := fun σ r Z' =>
    integralUpdate (fun q => rhs σ q Z') (Z' k) r
  let V : ℝ → ℝ → Config N → Pos := fun σ q Z' =>
    velocity (backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z')
  have hP_eq : ∀ σ r Z', Pfun σ r Z' =
      backgroundPath α χ row flow.Φ n σ N i j (t + 1) k r Z' := by
    intro σ r Z'
    exact (m7BackgroundSucc_path_eq (α := α) (χ := χ) (row := row) (Φ := flow.Φ) hk σ r Z').symm
  have hPV : ∀ σ q Z', velocity (Pfun σ q Z') = V σ q Z' := by
    intro σ q Z'
    exact congrArg (fun w : Phase => velocity w) (hP_eq σ q Z')
  have hVcont : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => V p.2.1 p.1 p.2.2) := by
    have hPcont := m6_moving_background_sgc (f := f) (row := row)
      hα hf flow hclamped hχ hrow n hN i j (t + 1) k
    have hvel : ContDiff ℝ 1 (fun z : Phase => velocity z) := by
      simpa [velocity] using (ContinuousLinearMap.snd ℝ Pos Pos).contDiff
    have hcomp := hvel.comp hPcont
    simpa [Function.comp_def, V] using hcomp
  have hVs : ContDiff ℝ 1 (fun p : ℝ × Config N => V s p.1 p.2) := contDiff_fix_base hVcont s
  have hVZ : ContDiff ℝ 1 (fun p : ℝ × ℝ => V p.1 p.2 Z) := contDiff_fix_Z_swap hVcont Z
  have hPall : ∀ v ∈ Set.Icc (0 : ℝ) u,
      TsRegular T N s v Z (fun σ r Z' => Pfun σ r Z') := by
    intro v _hv
    have hfun : (fun σ r Z' => Pfun σ r Z') =
        fun σ r Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k r Z' := by
      funext σ r Z'
      exact hP_eq σ r Z'
    rw [hfun]
    exact m6_backgroundPath_tsRegular (f := f) (row := row)
      hα hf flow hclamped hχ hrow n hN i j (t + 1) k (u := v) hsP Z
  have hVintmark : ∀ j' : Fin N, DifferentiableAt ℝ
      (fun z : Phase => ∫ q in (0 : ℝ)..u,
        velocity (integralUpdate (fun p => rhs s p (Function.update Z j' z))
          ((Function.update Z j' z) k) q)) (Z j') := by
    intro j'
    have hfun : (fun z : Phase => ∫ q in (0 : ℝ)..u,
        velocity (integralUpdate (fun p => rhs s p (Function.update Z j' z))
          ((Function.update Z j' z) k) q)) =
        fun z : Phase => ∫ q in (0 : ℝ)..u, V s q (Function.update Z j' z) := by
      funext z
      exact intervalIntegral.integral_congr (fun q _hq => hPV s q (Function.update Z j' z))
    rw [hfun]
    exact (hasFDerivAt_intervalIntegral_mark
      (G := fun q Z' => V s q Z') hVs u j' Z).differentiableAt
  have hVDN : phaseNewtonGen α N Z
      (fun Z' => ∫ q in (0 : ℝ)..u,
        velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)) =
      ∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z
        (fun Z' => velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)) := by
    have h1 : (fun Z' => ∫ q in (0 : ℝ)..u,
        velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)) =
        fun Z' => ∫ q in (0 : ℝ)..u, V s q Z' := by
      funext Z'
      exact intervalIntegral.integral_congr (fun q _hq => hPV s q Z')
    have h2 : (fun q => phaseNewtonGen α N Z
        (fun Z' => velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q))) =
        fun q => phaseNewtonGen α N Z (fun Z' => V s q Z') := by
      funext q
      congr 1
      funext Z'
      exact hPV s q Z'
    rw [h1, h2]
    exact phaseNewtonGen_intervalIntegral_comm_contDiff (G := fun q Z' => V s q Z') hVs u
  have hVDNint : IntervalIntegrable
      (fun q => phaseNewtonGen α N Z
        (fun Z' => velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q)))
      volume (0 : ℝ) u := by
    have h2 : (fun q => phaseNewtonGen α N Z
        (fun Z' => velocity (integralUpdate (fun p => rhs s p Z') (Z' k) q))) =
        fun q => phaseNewtonGen α N Z (fun Z' => V s q Z') := by
      funext q
      congr 1
      funext Z'
      exact hPV s q Z'
    rw [h2]
    exact (continuous_phaseNewtonGen_of_contDiff (G := fun q Z' => V s q Z') hVs).intervalIntegrable 0 u
  have hVσ : HasDerivWithinAt
      (fun σ => ∫ q in (0 : ℝ)..u, velocity (integralUpdate (fun p => rhs σ p Z) (Z k) q))
      (∫ q in (0 : ℝ)..u, derivWithin
        (fun σ' => velocity (integralUpdate (fun p => rhs σ' p Z) (Z k) q))
        (profileTimeInterval T) s) (profileTimeInterval T) s := by
    have h1 : (fun σ => ∫ q in (0 : ℝ)..u,
        velocity (integralUpdate (fun p => rhs σ p Z) (Z k) q)) =
        fun σ => ∫ q in (0 : ℝ)..u, V σ q Z := by
      funext σ
      exact intervalIntegral.integral_congr (fun q _hq => hPV σ q Z)
    have h2 : (fun q => derivWithin
        (fun σ' => velocity (integralUpdate (fun p => rhs σ' p Z) (Z k) q))
        (profileTimeInterval T) s) =
        fun q => derivWithin (fun σ' => V σ' q Z) (profileTimeInterval T) s := by
      funext q
      congr 1
      funext σ'
      exact hPV σ' q Z
    rw [h1, h2]
    exact hasDerivWithinAt_intervalIntegral_contDiff (G := fun σ q => V σ q Z) hVZ hsP huniq
  have hVσint : IntervalIntegrable
      (fun q => derivWithin
        (fun σ' => velocity (integralUpdate (fun p => rhs σ' p Z) (Z k) q))
        (profileTimeInterval T) s) volume (0 : ℝ) u := by
    have h2 : (fun q => derivWithin
        (fun σ' => velocity (integralUpdate (fun p => rhs σ' p Z) (Z k) q))
        (profileTimeInterval T) s) =
        fun q => derivWithin (fun σ' => V σ' q Z) (profileTimeInterval T) s := by
      funext q
      congr 1
      funext σ'
      exact hPV σ' q Z
    rw [h2]
    exact (continuous_derivWithin_sigma (G := fun σ q => V σ q Z) hVZ huniq).intervalIntegrable 0 u
  have hVFTC : HasDerivAt
      (fun v => ∫ q in (0 : ℝ)..v,
        velocity (integralUpdate (fun p => rhs s p Z) (Z k) q))
      (velocity (integralUpdate (fun p => rhs s p Z) (Z k) u)) u := by
    have hfun : (fun q => velocity (integralUpdate (fun p => rhs s p Z) (Z k) q)) =
        fun q => V s q Z := by
      funext q
      exact hPV s q Z
    rw [hfun, hPV s u Z]
    exact hasDerivAt_intervalIntegral_right_of_continuous
      (continuous_fixed_r_of_contDiff hVcont s Z) u
  have hVrderiv : ∀ r ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r'))
        (deriv (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r')) r) r := by
    intro r _hr
    have hfun : (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r')) =
        fun r' => V s r' Z := by
      funext r'
      exact hPV s r' Z
    rw [hfun]
    exact hasDerivAt_fixed_r_of_contDiff hVcont s r Z
  have hVrint : IntervalIntegrable
      (fun r => deriv (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r')) r)
      volume (0 : ℝ) u := by
    have hfun : (fun r' => velocity (integralUpdate (fun p => rhs s p Z) (Z k) r')) =
        fun r' => V s r' Z := by
      funext r'
      exact hPV s r' Z
    rw [hfun]
    exact (continuous_deriv_fixed_r_of_contDiff hVcont s Z).intervalIntegrable 0 u
  have hpos := mathcalTsGen_integralUpdate_position_eq
    (α := α) (T := T) (N := N) (Z := Z) (s := s) (u := u) (k := k)
    (rhs := rhs) huniq hu.1 hPall hVintmark hVDN hVDNint hVσ hVσint hVFTC hVrderiv hVrint
  have hLHS : backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z =
      mathcalTsGen α T N s u Z (fun σ r Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r) := by
    unfold backgroundVariationTs
    rw [mathcalTs_eq_mathcalTsGen]
    congr 1
    funext σ r Z'
    exact (hP_eq σ r Z').symm
  have hRHSfun : ∀ r : ℝ,
      mathcalTsGen α T N s r Z (fun σ r' Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r') =
      backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z := by
    intro r
    unfold backgroundVariationTs
    rw [mathcalTs_eq_mathcalTsGen]
    congr 1
    funext σ r' Z'
    exact hP_eq σ r' Z'
  rw [hLHS, hpos]
  refine intervalIntegral.integral_congr (fun r _hr => ?_)
  exact congrArg (fun w : Phase => velocity w) (hRHSfun r)

end RieszChaos.ProofsB.S11Migrate.M7
