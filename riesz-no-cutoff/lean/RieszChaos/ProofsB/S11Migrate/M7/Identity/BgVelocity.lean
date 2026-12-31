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

/-- Chain-rule value of `mathcalTs` on the background forcing equals
`m7BackgroundStepDeriv`. -/
lemma m7BackgroundSuccRhs_ts_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hsP : s ∈ profileTimeInterval T)
    (i j : Fin N) (t : ℕ) (k : Fin N) (q : ℝ) (Z : Config N) :
    mathcalTsGen α T N s q Z
        (fun σ r Z' => m7BackgroundSuccRhs α χ row flow.Φ n σ N i j t k r Z') =
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k q Z := by
  classical
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith [hf.hT] : (0 : ℝ) < T + 1)) s hsP
  let lval : ℝ := m7BackgroundStepLval row n t N
  let S : Finset (Fin N) := (predictionIndexSet i j).erase k
  let Q : Phase → Pos := fun w => predictionQ α χ row N lval (position w) (velocity w)
  let A : Fin N → ℝ → ℝ → Config N → Phase := fun _ σ r Z' =>
    backgroundPath α χ row flow.Φ n σ N i j t k r Z'
  let B : Fin N → ℝ → ℝ → Config N → Phase := fun p' σ r Z' =>
    backgroundPath α χ row flow.Φ n σ N i j t p' r Z'
  have hQdiff : Differentiable ℝ Q := by
    have h := (RieszChaos.contDiff_predictionQ_fun (α := α) hχ row N lval).differentiable (by simp)
    simpa [Q, position, velocity] using h
  have hregA : ∀ p' ∈ S, TsRegular T N s q Z (A p') := by
    intro p' _hp'
    have h := m6_backgroundPath_tsRegular (f := f) (row := row)
      hα hf flow hclamped hχ hrow n hN i j t k (u := q) hsP Z
    simpa [A] using h
  have hregB : ∀ p' ∈ S, TsRegular T N s q Z (B p') := by
    intro p' _hp'
    have h := m6_backgroundPath_tsRegular (f := f) (row := row)
      hα hf flow hclamped hχ hrow n hN i j t p' (u := q) hsP Z
    simpa [B] using h
  have hQ : ∀ p' ∈ S, DifferentiableAt ℝ Q (A p' s q Z - B p' s q Z) :=
    fun _ _ => hQdiff.differentiableAt
  have hchain := mathcalTsGen_predictionQ_scaled_finset_sum
    (α := α) (T := T) (N := N) (Z := Z) (s := s) (u := q)
    ((N : ℝ)⁻¹) S (Q := Q) (A := A) (B := B) huniq hQ hregA hregB
  have hfun : (fun σ r Z' => ((N : ℝ)⁻¹) • ∑ p' ∈ S, Q (A p' σ r Z' - B p' σ r Z')) =
      (fun σ r Z' => m7BackgroundSuccRhs α χ row flow.Φ n σ N i j t k r Z') := by
    funext σ r Z'
    simp only [S, Q, A, B, m7BackgroundSuccRhs, lval, position, velocity]
  rw [hfun] at hchain
  rw [hchain]
  unfold m7BackgroundStepDeriv
  simp only [one_div]
  rfl

/-- **Background velocity identity.** -/
theorem m7BackgroundStep_velocity_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i j : Fin N) (t : ℕ) {k : Fin N} (hk : k ∈ predictionIndexSet i j)
    (Z : Config N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
      m7BackgroundStepBoundary α χ row N i j k (m7BackgroundStepLval row n t N) Z +
        ∫ r in (0 : ℝ)..u, m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z := by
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
  have hP_eq : ∀ σ r Z', Pfun σ r Z' =
      backgroundPath α χ row flow.Φ n σ N i j (t + 1) k r Z' := by
    intro σ r Z'
    exact (m7BackgroundSucc_path_eq (α := α) (χ := χ) (row := row) (Φ := flow.Φ) hk σ r Z').symm
  have hR : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => rhs p.2.1 p.1 p.2.2) := by
    simpa [rhs] using m7BackgroundSuccRhs_contDiff (f := f) hα hf flow hclamped hχ hrow n hN i j t k
  have hRs : ContDiff ℝ 1 (fun p : ℝ × Config N => rhs s p.1 p.2) := contDiff_fix_base hR s
  have hRZ : ContDiff ℝ 1 (fun p : ℝ × ℝ => rhs p.1 p.2 Z) := contDiff_fix_Z_swap hR Z
  have hGmark : ∀ j' : Fin N, DifferentiableAt ℝ
      (fun z : Phase => ∫ q in (0 : ℝ)..u, rhs s q (Function.update Z j' z)) (Z j') := by
    intro j'
    exact (hasFDerivAt_intervalIntegral_mark (G := fun q Z' => rhs s q Z') hRs u j' Z).differentiableAt
  have hDN : phaseNewtonGen α N Z (fun Z' => ∫ q in (0 : ℝ)..u, rhs s q Z') =
      ∫ q in (0 : ℝ)..u, phaseNewtonGen α N Z (rhs s q) :=
    phaseNewtonGen_intervalIntegral_comm_contDiff (G := fun q Z' => rhs s q Z') hRs u
  have hDNint : IntervalIntegrable
      (fun q => phaseNewtonGen α N Z (rhs s q)) volume (0 : ℝ) u :=
    (continuous_phaseNewtonGen_of_contDiff (G := fun q Z' => rhs s q Z') hRs).intervalIntegrable 0 u
  have hσ : HasDerivWithinAt (fun σ => ∫ q in (0 : ℝ)..u, rhs σ q Z)
      (∫ q in (0 : ℝ)..u, derivWithin (fun σ' => rhs σ' q Z) (profileTimeInterval T) s)
      (profileTimeInterval T) s :=
    hasDerivWithinAt_intervalIntegral_contDiff (G := fun σ q => rhs σ q Z) hRZ hsP huniq
  have hσint : IntervalIntegrable
      (fun q => derivWithin (fun σ' => rhs σ' q Z) (profileTimeInterval T) s)
      volume (0 : ℝ) u :=
    (continuous_derivWithin_sigma (G := fun σ q => rhs σ q Z) hRZ huniq).intervalIntegrable 0 u
  have hcontR : Continuous (fun q : ℝ => rhs s q Z) := continuous_fixed_r_of_contDiff hR s Z
  have huFTC : HasDerivAt (fun v => ∫ q in (0 : ℝ)..v, rhs s q Z) (rhs s u Z) u :=
    hasDerivAt_intervalIntegral_right_of_continuous hcontR u
  have hrderiv : ∀ r ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun r' => rhs s r' Z) (deriv (fun r' => rhs s r' Z) r) r :=
    fun r _hr => hasDerivAt_fixed_r_of_contDiff hR s r Z
  have hrint : IntervalIntegrable (fun r => deriv (fun r' => rhs s r' Z) r)
      volume (0 : ℝ) u :=
    (continuous_deriv_fixed_r_of_contDiff hR s Z).intervalIntegrable 0 u
  have hPreg : TsRegular T N s u Z (fun σ r Z' => Pfun σ r Z') := by
    have hfun : (fun σ r Z' => Pfun σ r Z') =
        fun σ r Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k r Z' := by
      funext σ r Z'
      exact hP_eq σ r Z'
    rw [hfun]
    exact m6_backgroundPath_tsRegular (f := f) (row := row)
      hα hf flow hclamped hχ hrow n hN i j (t + 1) k hsP Z
  have hvel := mathcalTsGen_integralUpdate_velocity_eq
    (α := α) (T := T) (N := N) (Z := Z) (s := s) (u := u) (k := k)
    (rhs := rhs) huniq hGmark hDN hDNint hσ hσint huFTC hrderiv hrint hPreg
  have hLHS : backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z =
      mathcalTsGen α T N s u Z (fun σ r Z' =>
        integralUpdate (fun q => rhs σ q Z') (Z' k) r) := by
    unfold backgroundVariationTs
    rw [mathcalTs_eq_mathcalTsGen]
    congr 1
    funext σ r Z'
    -- goal: backgroundPath ... (t+1) ... = integralUpdate ...
    exact (hP_eq σ r Z').symm
  rw [hLHS, hvel]
  rw [← m7BackgroundStepBoundary_eq_newton_sub_rhs (f := f) (row := row) (flow := flow)
    hsP i j t k Z]
  congr 1
  refine intervalIntegral.integral_congr (fun q _hq => ?_)
  exact m7BackgroundSuccRhs_ts_eq (f := f) hα hf flow hclamped hχ hrow n hN hsP
    i j t k q Z

end RieszChaos.ProofsB.S11Migrate.M7
