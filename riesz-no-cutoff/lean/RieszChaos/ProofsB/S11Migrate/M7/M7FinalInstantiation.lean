module

public import RieszChaos.ProofsB.S11Migrate.M7.M7FinalAdapters
public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.TrialTransfer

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

/-- The full `cut_LT` integrand is interval integrable as soon as its good
and bad parts are: the good indicator splits the integrand pointwise. This
bridges the two-conjunct `IntervalIntegrable` field of `M7ScoreCutFields`
(and of the B-III field family) to the three-conjunct shape used by the
final recurrence adapters. -/
lemma m7_intervalIntegrable_full_of_good_bad
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N)
    (hInt : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
          |cut_LT flow (velocityScore f) χ row n s i j u Z|)
        (productLaw f s N))
    (hgood : IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (velocityScore f) χ row n s i j u Z|)
        ∂(productLaw f s N)) volume 0 (signH row N))
    (hbad : IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N,
        (1 - goodIndRow α T f χ row flow s N Z) *
          ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (velocityScore f) χ row n s i j u Z|)
        ∂(productLaw f s N)) volume 0 (signH row N)) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N,
        (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
          |cut_LT flow (velocityScore f) χ row n s i j u Z|
        ∂(productLaw f s N)) volume 0 (signH row N) := by
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
  have hsum : IntervalIntegrable (fun u : ℝ =>
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (velocityScore f) χ row n s i j u Z|)
        ∂(productLaw f s N)) +
      (∫ Z : Config N,
        (1 - goodIndRow α T f χ row flow s N Z) *
          ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (velocityScore f) χ row n s i j u Z|)
        ∂(productLaw f s N))) volume 0 (signH row N) := hgood.add hbad
  refine hsum.congr_ae ?_
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro u hu
  have hu' : u ∈ Set.Ioc (0 : ℝ) (signH row N) := by
    simpa [Set.uIoc_of_le hh0] using hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) :=
    ⟨le_of_lt hu'.1, hu'.2⟩
  let F : Config N → ℝ := fun Z =>
    (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
      |cut_LT flow (velocityScore f) χ row n s i j u Z|
  have hIntTotal : Integrable F (productLaw f s N) := hInt u huIcc
  have hIntGood : Integrable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z * F Z) (productLaw f s N) :=
    goodIndRow_mul_integrable (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) hgoodmeas hIntTotal
  have hIntBad : Integrable (fun Z : Config N =>
      (1 - goodIndRow α T f χ row flow s N Z) * F Z) (productLaw f s N) :=
    one_sub_goodIndRow_mul_integrable (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) hgoodmeas hIntTotal
  classical
  dsimp only
  change (∫ Z : Config N, goodIndRow α T f χ row flow s N Z * F Z
        ∂(productLaw f s N)) +
      (∫ Z : Config N, (1 - goodIndRow α T f χ row flow s N Z) * F Z
        ∂(productLaw f s N)) =
    ∫ Z : Config N, F Z ∂(productLaw f s N)
  rw [← integral_add hIntGood hIntBad]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  dsimp only [F]
  have hg : goodIndRow α T f χ row flow s N Z =
      if PredictionGoodRow 1 α T f χ row flow s N Z then (1 : ℝ) else 0 := rfl
  by_cases hZ : PredictionGoodRow 1 α T f χ row flow s N Z <;>
    simp [hg, hZ]

/-- The three remaining non-recurrence score fields of `M7ScoreCutFields`
(m2/m3 LT integrability and the m4 bad-part bound), in the exact two-conjunct
`intervalIntegrable_LT` shape of `M7ScoreCutFields`. The tiny and good
bounds are already proved in the B-IV score package. -/
structure M7ScoreRegularityFields (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) : Prop where
  /-- m2/m3: pointwise `Z`-integrability of the `cut_LT` integrand. -/
  integrable_LT : ∀ᶠ n : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f),
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            (productLaw f s N)
  /-- m3: interval-integrability in `u` of the good/bad split inner integrals. -/
  intervalIntegrable_LT : ∀ᶠ n : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f),
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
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
                ∂(productLaw f s N)) volume 0 (signH row N)
  /-- m4: bad-part estimate. -/
  bad_bound : ∀ᶠ n : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f),
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreBadPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N

/-- The three-conjunct `hIIntLT` shape required by the final recurrence
adapters, obtained from the two-conjunct regularity field by adding the full
integrand's interval integrability. -/
lemma m7_three_conjunct_intervalIntegrable_LT
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {N : ℕ} {s : ℝ}
    {i j : Fin N}
    (hf : StrongProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (_hij : i ≠ j)
    (hInt : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
          |cut_LT flow (velocityScore f) χ row n s i j u Z|)
        (productLaw f s N))
    (hsplit :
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
            ∂(productLaw f s N)) volume 0 (signH row N)) :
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
            ∂(productLaw f s N)) volume 0 (signH row N) :=
  ⟨m7_intervalIntegrable_full_of_good_bad (hf.toBaseProfile) hα hχ hrow hs hN
      hInt hsplit.1 hsplit.2, hsplit.1, hsplit.2⟩

/-- Local score field package from the two clamped step identities and the
three regularity fields. -/
theorem m7ScoreCutFields_of_clamped_identities_and_reg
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
    (hreg : M7ScoreRegularityFields α T f χ row) :
    M7ScoreCutFields α T f χ row := by
  have hIIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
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
                ∂(productLaw f s N)) volume 0 (signH row N) := by
    filter_upwards [hreg.integrable_LT, hreg.intervalIntegrable_LT] with n hInt hII
    intro flow hcl
    filter_upwards [hInt flow hcl, hII flow hcl, eventually_ge_atTop (1 : ℕ)]
      with N hIntN hIIN hN
    intro s hs i j hij
    exact m7_three_conjunct_intervalIntegrable_LT hf hα hχ hrow hN hs hij
      (fun u hu => hIntN s hs i j hij u hu) (hIIN s hs i j hij)
  exact m7ScoreCutFields_of_clamped_identities_final hα hf hχ hrow hd
    hIdBg hIdTau hreg.integrable_LT hIIntLT hreg.bad_bound

/-- Global final score instantiation: the two clamped step identities, stated
for every `SgcPath` profile in the eventual/uniform shape, together with the
three regularity fields in the exact `M7ScoreCutFields` shape, imply
`cut_transcost_input`. -/
theorem m7_cut_transcost_input_of_clamped_identities_and_reg
    (hIdBg : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow},
      IsRieszExponent α → SgcPath α T f → SmoothCutoff χ → IsSignScaleRow row →
      (row.d : ℝ) ≤ 2 - α →
      ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
        CoulombCutoff.IsTimeDepFlow
          (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
        ∀ᶠ N : ℕ in atTop,
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hIdTau : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow},
      IsRieszExponent α → SgcPath α T f → SmoothCutoff χ → IsSignScaleRow row →
      (row.d : ℝ) ≤ 2 - α →
      ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
        CoulombCutoff.IsTimeDepFlow
          (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
        ∀ᶠ N : ℕ in atTop,
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hReg : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ},
      IsRieszExponent α → StrongProfile α T f →
      ∀ {χ : ℝ → ℝ}, SmoothCutoff χ → ∀ {row : ScalesRow}, IsSignScaleRow row →
      (row.d : ℝ) ≤ 2 - α → M7ScoreRegularityFields α T f χ row) :
    cut_transcost_input := by
  intro α T f hα hf row hrow hd χ hχ
  have hpath : SgcPath α T f := sgl_path_of_base hf.toBaseProfile
  exact m7_cut_transcost_input_of_fields hα hf hrow hd hχ
    (m7ScoreCutFields_of_clamped_identities_and_reg hα hf hχ hrow hd
      (fun n hn flow hcl => by
        filter_upwards [hIdBg hα hpath hχ hrow hd n hn flow hcl] with N hN
        intro s hs i j _hij Z hgood
        exact hN s hs i j Z hgood)
      (fun n hn flow hcl => by
        filter_upwards [hIdTau hα hpath hχ hrow hd n hn flow hcl] with N hN
        intro s hs i j _hij Z hgood
        exact hN s hs i j Z hgood)
      (hReg hα hf hχ hrow hd))

/-- Final score-transport endpoint: under the two clamped identities and the
three regularity fields, every score trial satisfies `cut_transport_at`. -/
theorem cut_transport_score_of_clamped_identities_and_reg
    (hIdBg : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow},
      IsRieszExponent α → SgcPath α T f → SmoothCutoff χ → IsSignScaleRow row →
      (row.d : ℝ) ≤ 2 - α →
      ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
        CoulombCutoff.IsTimeDepFlow
          (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
        ∀ᶠ N : ℕ in atTop,
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hIdTau : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow},
      IsRieszExponent α → SgcPath α T f → SmoothCutoff χ → IsSignScaleRow row →
      (row.d : ℝ) ≤ 2 - α →
      ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
        CoulombCutoff.IsTimeDepFlow
          (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
        ∀ᶠ N : ℕ in atTop,
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
            PredictionGoodRow 1 α T f χ row flow s N Z →
              M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hReg : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ},
      IsRieszExponent α → StrongProfile α T f →
      ∀ {χ : ℝ → ℝ}, SmoothCutoff χ → ∀ {row : ScalesRow}, IsSignScaleRow row →
      (row.d : ℝ) ≤ 2 - α → M7ScoreRegularityFields α T f χ row) :
    ∀ D : CutTrial, cut_is_score D → cut_transport_at D :=
  fun D hD => cut_transport_score
    (m7_cut_transcost_input_of_clamped_identities_and_reg hIdBg hIdTau hReg) D hD

end RieszChaos.ProofsB.S11Migrate.M7
