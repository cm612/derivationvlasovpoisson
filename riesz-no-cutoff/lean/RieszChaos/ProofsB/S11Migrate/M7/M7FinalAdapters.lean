module

public import RieszChaos.ProofsB.S11Migrate.M7.M7RecurrenceAdapters
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundComparison

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S11

/-- Background steps from the clamped background identity alone: the proved
comparison theorem `m7BackgroundStepComparison_eventually` eliminates the
comparison predicate under `SgcPath`. -/
theorem m7BackgroundSteps_eventually_of_clamped_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepIdentity α T f χ row flow n s N i j Z) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 K α T f χ row flow n s N i j Z :=
  m7BackgroundSteps_eventually (flow := flow) (n := n) hα hχ hrow hdα hId
    (m7BackgroundStepComparison_eventually (n := n) flow hα hf hχ hrow hdα)

/-- Fixed-threshold background-step adapter with both comparison inputs
eliminated. -/
theorem m7BackgroundSteps_eventually_fixedK_of_clamped_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ} {K : ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hK : m7BackgroundStepK α row χ hχ ≤ K)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepIdentity α T f χ row flow n s N i j Z) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundSteps 2 K α T f χ row flow n s N i j Z :=
  m7BackgroundSteps_eventually_fixedK_of_identity_comparison
    (flow := flow) (n := n) (K := K) hα hχ hrow hdα hK hId
    (m7BackgroundStepComparison_eventually (n := n) flow hα hf hχ hrow hdα)

/-- Uniform-in-`n`, uniform-in-flow background-step conclusion from the
clamped background identity alone, in the exact `i ≠ j` downstream shape. -/
theorem m7BackgroundSteps_uniform_of_clamped_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 (m7StepK α row χ hχ)
              α T f χ row flow n s N i j Z := by
  intro n hn flow hcl
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hK0 : 0 ≤ m7BackgroundStepK α row χ hχ :=
    m7BackgroundStepK_nonneg hα row χ hχ
  have hK := m7BackgroundStepK_le_m7StepK α row χ hχ
  filter_upwards [hId n hn flow hcl,
      m7BackgroundStepComparison_eventually (n := n) flow hα hf hχ hrow hdα,
      eventually_ge_atTop (1 : ℕ)] with N hIdN hCmpN hN
  intro s hs i j hij Z hgood
  have h0 := m7_backgroundSteps_two_of_identity_comparison
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hd hdα flow
    (hIdN s hs i j hij Z hgood) (hCmpN s hs i j Z hgood) hN hs
  exact m7BackgroundSteps_mono_K hrow hN hK0 hK h0

/-- Uniform-in-`n`, uniform-in-flow tested-step conclusion from the clamped
tested identity alone, in the exact `i ≠ j` downstream shape. -/
theorem m7TestedSteps_uniform_of_clamped_identity_ne
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 (m7StepK α row χ hχ)
              α T f χ row flow n s N i j Z := by
  intro n hn flow hcl
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hK := m7TestedStepK_le_m7StepK α row χ hχ
  filter_upwards [hId n hn flow hcl,
      m7TestedStepComparison_eventually (n := n) flow hα hf hχ hrow hdα]
    with N hIdN hCmpN
  intro s hs i j hij Z hgood
  exact m7TestedSteps_of_inputs_uniform (flow := flow) (n := n)
    (s := s) (N := N) (i := i) (j := j) (Z := Z) (K := m7StepK α row χ hχ)
    hα hχ hrow hd hdα hK (hIdN s hs i j hij Z hgood)
    (hCmpN s hs i j Z hgood)

/-- Both uniform step packages from the two clamped identities alone. -/
theorem m7Steps_uniform_of_clamped_identities_final
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hIdBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hIdTau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z) :
    (∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 (m7StepK α row χ hχ)
              α T f χ row flow n s N i j Z) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 (m7StepK α row χ hχ)
              α T f χ row flow n s N i j Z) :=
  ⟨m7BackgroundSteps_uniform_of_clamped_identity
      (f := f) (χ := χ) (row := row) hα hf hχ hrow hdα hIdBg,
    m7TestedSteps_uniform_of_clamped_identity_ne
      (f := f) (χ := χ) (row := row) hα hf hχ hrow hdα hIdTau⟩

/-- Assemble `M7ScoreCutFields` from the two clamped identities alone (both
comparison inputs are eliminated by the proved comparison theorems) and the
three LT/bad fields. -/
theorem m7ScoreCutFields_of_clamped_identities_final
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hIdBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hIdTau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            (productLaw f s N))
    (hIIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                  |cut_LT flow (velocityScore f) χ row n s i j u Z|
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N))
    (hBad : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreBadPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N) :
    M7ScoreCutFields α T f χ row := by
  have hfpath : SgcPath α T f := sgl_path_of_base hf.toBaseProfile
  obtain ⟨hbg, htau⟩ := m7Steps_uniform_of_clamped_identities_final
    (f := f) (χ := χ) (row := row) hα hfpath hχ hrow hd hIdBg hIdTau
  exact m7sc_score_cutFields hα hf hχ hrow hd (m7StepK_nonneg hα row χ hχ)
    hbg htau hIntLT hIIntLT hBad

/-- Direct adapter to the conditional positive-profile score
`cut_transcost_input` from the two clamped identities alone and the LT/bad
fields. -/
theorem m7sc_cut_transcost_input_of_clamped_identities_final
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hIdBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hIdTau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            (productLaw f s N))
    (hIIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                  |cut_LT flow (velocityScore f) χ row n s i j u Z|
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N))
    (hBad : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreBadPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          cut_transcost flow f (velocityScore f) χ row n N s ≤
            C * (N : ℝ) ^ η * transcostBound row N := by
  have hfpath : SgcPath α T f := sgl_path_of_base hf.toBaseProfile
  obtain ⟨hbg, htau⟩ := m7Steps_uniform_of_clamped_identities_final
    (f := f) (χ := χ) (row := row) hα hfpath hχ hrow hd hIdBg hIdTau
  exact m7sc_cut_transcost_input hα hf hχ hrow hd (m7StepK_nonneg hα row χ hχ)
    hbg htau hIntLT hIIntLT hBad

end RieszChaos.ProofsB.S11Migrate.M7
