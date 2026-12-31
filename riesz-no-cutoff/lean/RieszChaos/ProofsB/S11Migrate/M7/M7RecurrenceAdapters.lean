module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundFinal
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedMain
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedComparison
public import RieszChaos.ProofsB.M7Score.M7ScoreFinal
public import RieszChaos.ProofsB.SignCore.SglPath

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

/-- The common `N`- and flow-independent threshold for both recurrence
packages, combining the explicit background and tested constants. -/
noncomputable def m7StepK (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : ℝ :=
  max (m7BackgroundStepK α row χ hχ)
    (18 * m7UniformSplitC α row χ hχ)

lemma m7StepK_nonneg {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    0 ≤ m7StepK α row χ hχ := by
  unfold m7StepK
  exact le_max_of_le_left (m7BackgroundStepK_nonneg hα row χ hχ)

lemma m7BackgroundStepK_le_m7StepK (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) :
    m7BackgroundStepK α row χ hχ ≤ m7StepK α row χ hχ :=
  le_max_left _ _

lemma m7TestedStepK_le_m7StepK (α : ℝ)
    (row : ScalesRow) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    18 * m7UniformSplitC α row χ hχ ≤ m7StepK α row χ hχ :=
  le_max_right _ _

/-- Tested steps from the tested clamped identity alone: the already proved
comparison theorem supplies `M7TestedStepComparison` under `SgcPath`. -/
theorem m7TestedSteps_eventually_of_clamped_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepIdentity α T f χ row flow n s N i j Z) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 K α T f χ row flow n s N i j Z :=
  m7TestedSteps_eventually (flow := flow) (n := n) hα hχ hrow hdα hId
    (m7TestedStepComparison_eventually (n := n) flow hα hf hχ hrow hdα)

/-- Fixed-threshold form of the tested-step adapter: for every `K` above
the explicit tested threshold `18 * m7UniformSplitC`, the single clamped
tested identity input gives `M7TestedSteps 2 K`, uniformly in `s`. -/
theorem m7TestedSteps_eventually_fixedK_of_clamped_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ} {K : ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hK : 18 * m7UniformSplitC α row χ hχ ≤ K)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepIdentity α T f χ row flow n s N i j Z) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedSteps 2 K α T f χ row flow n s N i j Z := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [hId, m7TestedStepComparison_eventually (n := n) flow
      hα hf hχ hrow hdα] with N hIdN hCmpN
  intro s hs i j Z hgood
  exact m7TestedSteps_of_inputs_uniform (flow := flow) (n := n)
    (s := s) (N := N) (i := i) (j := j) (Z := Z) (K := K)
    hα hχ hrow hd hdα hK (hIdN s hs i j Z hgood) (hCmpN s hs i j Z hgood)

/-- Uniform-in-`n`, uniform-in-flow form of the tested-step conclusion,
with the fixed threshold `m7StepK`.  The clamped flow hypothesis enters
only through the named clamped identity input. -/
theorem m7TestedSteps_uniform_of_clamped_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7TestedSteps 2 (m7StepK α row χ hχ)
                α T f χ row flow n s N i j Z := by
  intro n hn flow hclamped
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hK := m7TestedStepK_le_m7StepK α row χ hχ
  have hcmp := m7TestedStepComparison_eventually (n := n) flow
    hα hf hχ hrow hdα
  filter_upwards [hId n hn flow hclamped, hcmp] with N hIdN hCmpN
  intro s hs i j Z hgood
  exact m7TestedSteps_of_inputs_uniform (flow := flow) (n := n)
    (s := s) (N := N) (i := i) (j := j) (Z := Z) (K := m7StepK α row χ hχ)
    hα hχ hrow hd hdα hK (hIdN s hs i j Z hgood) (hCmpN s hs i j Z hgood)

/-- Uniform-in-`n`, uniform-in-flow background-step conclusion from the
two exact remaining background inputs, with the fixed threshold `m7StepK`. -/
theorem m7BackgroundSteps_uniform_of_clamped_identity_comparison
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmp : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepComparison α T f χ row flow n s N i j Z) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 (m7StepK α row χ hχ)
              α T f χ row flow n s N i j Z := by
  intro n hn flow hclamped
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hK0 : 0 ≤ m7BackgroundStepK α row χ hχ :=
    m7BackgroundStepK_nonneg hα row χ hχ
  have hK := m7BackgroundStepK_le_m7StepK α row χ hχ
  filter_upwards [hId n hn flow hclamped, hCmp n hn flow,
      eventually_ge_atTop (1 : ℕ)] with N hIdN hCmpN hN
  intro s hs i j Z hgood
  have hstep := hIdN s hs i j Z hgood
  have hcomp := hCmpN s hs i j Z hgood
  have h0 := m7_backgroundSteps_two_of_identity_comparison
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hd hdα flow hstep hcomp hN hs
  exact m7BackgroundSteps_mono_K hrow hN hK0 hK h0

/-- Fixed-threshold form of the background-step adapter: for every `K`
above the explicit background threshold `m7BackgroundStepK`, the clamped
background identity and the comparison predicate give
`M7BackgroundSteps 2 K`, uniformly in `s`. -/
theorem m7BackgroundSteps_eventually_fixedK_of_identity_comparison
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ} {K : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hK : m7BackgroundStepK α row χ hχ ≤ K)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmp : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepComparison α T f χ row flow n s N i j Z) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundSteps 2 K α T f χ row flow n s N i j Z := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hK0 : 0 ≤ m7BackgroundStepK α row χ hχ :=
    m7BackgroundStepK_nonneg hα row χ hχ
  filter_upwards [hId, hCmp, eventually_ge_atTop (1 : ℕ)] with N hIdN hCmpN hN
  intro s hs i j Z hgood
  have hstep := hIdN s hs i j Z hgood
  have hcomp := hCmpN s hs i j Z hgood
  have h0 := m7_backgroundSteps_two_of_identity_comparison
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hd hdα flow hstep hcomp hN hs
  exact m7BackgroundSteps_mono_K hrow hN hK0 hK h0

/-- Combined eventual uniform step inputs with the single fixed threshold
`m7StepK`, in the exact shapes consumed by `m7sc_score_cutFields` and
`m7sc_cut_transcost_input`. -/
theorem m7Steps_uniform_of_clamped_identities
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hIdBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmpBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepComparison α T f χ row flow n s N i j Z)
    (hIdTau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z) :
    (∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7BackgroundSteps 2 (m7StepK α row χ hχ)
                α T f χ row flow n s N i j Z) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7TestedSteps 2 (m7StepK α row χ hχ)
                α T f χ row flow n s N i j Z) := by
  constructor
  · exact m7BackgroundSteps_uniform_of_clamped_identity_comparison
      (f := f) (χ := χ) (row := row) hα hχ hrow hdα hIdBg hCmpBg
  · exact m7TestedSteps_uniform_of_clamped_identity
      (f := f) (χ := χ) (row := row) hα hf hχ hrow hdα hIdTau

/-- Assemble the exact score `M7ScoreCutFields` from the clamped B-II
identity/comparison inputs, the already proved tested comparison, and the
three LT/bad fields. -/
theorem m7ScoreCutFields_of_clamped_identities
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hIdBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmpBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepComparison α T f χ row flow n s N i j Z)
    (hIdTau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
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
  obtain ⟨hbg, htau⟩ := m7Steps_uniform_of_clamped_identities
    (f := f) (χ := χ) (row := row) hα hfpath hχ hrow hd
    hIdBg hCmpBg hIdTau
  refine m7sc_score_cutFields hα hf hχ hrow hd (m7StepK_nonneg hα row χ hχ) ?_ ?_ hIntLT hIIntLT hBad
  · intro n hn flow hcl
    filter_upwards [hbg n hn flow hcl] with N hN
    intro s hs i j _hij Z hgood
    exact hN s hs i j Z hgood
  · intro n hn flow hcl
    filter_upwards [htau n hn flow hcl] with N hN
    intro s hs i j _hij Z hgood
    exact hN s hs i j Z hgood

/-- Direct adapter to the conditional positive-profile score
`cut_transcost_input` with the exact clamped-flow quantifiers. -/
theorem m7sc_cut_transcost_input_of_clamped_identities
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hIdBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmpBg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepComparison α T f χ row flow n s N i j Z)
    (hIdTau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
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
  obtain ⟨hbg, htau⟩ := m7Steps_uniform_of_clamped_identities
    (f := f) (χ := χ) (row := row) hα hfpath hχ hrow hd
    hIdBg hCmpBg hIdTau
  refine m7sc_cut_transcost_input hα hf hχ hrow hd (m7StepK_nonneg hα row χ hχ) ?_ ?_ hIntLT hIIntLT hBad
  · intro n hn flow hcl
    filter_upwards [hbg n hn flow hcl] with N hN
    intro s hs i j _hij Z hgood
    exact hN s hs i j Z hgood
  · intro n hn flow hcl
    filter_upwards [htau n hn flow hcl] with N hN
    intro s hs i j _hij Z hgood
    exact hN s hs i j Z hgood

end RieszChaos.ProofsB.S11Migrate.M7
