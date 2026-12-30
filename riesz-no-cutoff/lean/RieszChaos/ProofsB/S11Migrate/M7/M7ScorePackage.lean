module

public import RieszChaos.ProofsB.S11Migrate.M7.M7CutScoreParts
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11Main02
public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux
public import RieszChaos.ProofsB.S11.Fields.TinySupport
public import RieszChaos.ProofsB.S11.Fields.M3Base
public import RieszChaos.ProofsB.S11.Fields.M3Fields
public import RieszChaos.ProofsB.S11.Fields.SoftRegular
public import RieszChaos.ProofsB.S11.Fields.TinyDelta
public import RieszChaos.ProofsB.S11.M2.M2BareDecomp
public import RieszChaos.ProofsB.S11.M2.M2RowBackground
public import RieszChaos.ProofsB.S4.S4GoodMeas

/-!
# m7: score `cut_transcost` input package

Packages `cut_transcost_input` from the five numbered-job black boxes
`M7ScoreCutFields` (m2/m3 LT integrability, m4 bad part, m5/m6 tiny tail
and good part), with the uniform `n₀ ≥ 3` before the flow choice.  The split
of `cut_transcost` along the one-row good event is proved in
`M7CutScoreParts.lean`.  The legacy fixed-`s` `S11Input` package from the
m1/m2/m5/m6 fields is in `M7S11Package.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S11

/-! ## The numbered-job black boxes for the score `cut_transcost` estimate -/

/-- The five numbered-job fields for the score `cut_transcost` estimate,
stated with a single eventual threshold in `n` before the flow is chosen
(the exact quantifier order of `cut_transcost_input`). -/
structure M7ScoreCutFields (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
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
  /-- m5/m6: tiny-tail estimate. -/
  tiny_bound : ∀ᶠ n : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f),
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreTinyPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N
  /-- m1/m5/m6: good-part estimate before the tail. -/
  good_bound : ∀ᶠ n : ℕ in atTop,
    ∀ (flow : IndependentVlasovFlow α T f),
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreGoodPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N +
              m7ScoreTinyPart α T f χ row flow n s N

/-- The explicit numbered-job hypotheses imply the score
`cut_transcost_input` with the uniform `n₀ ≥ 3` before the flow. -/
theorem m7_cut_transcost_input_of_fields
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hf : StrongProfile α T f) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hfields : M7ScoreCutFields α T f χ row) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          cut_transcost flow f (velocityScore f) χ row n N s ≤
            C * (N : ℝ) ^ η * transcostBound row N := by
  -- A common eventual threshold in `n` for all five fields.
  have hev : ∀ᶠ n : ℕ in atTop,
      (∀ flow : IndependentVlasovFlow α T f,
        CoulombCutoff.IsTimeDepFlow
          (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
        (∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
          ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
            Integrable (fun Z : Config N =>
              (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                |cut_LT flow (velocityScore f) χ row n s i j u Z|)
              (productLaw f s N)) ∧
        (∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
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
                  ∂(productLaw f s N)) volume 0 (signH row N)) ∧
        (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
            m7ScoreBadPart α T f χ row flow n s N ≤
              C * (N : ℝ) ^ η * transcostBound row N) ∧
        (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
            m7ScoreTinyPart α T f χ row flow n s N ≤
              C * (N : ℝ) ^ η * transcostBound row N) ∧
        (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
          ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
            m7ScoreGoodPart α T f χ row flow n s N ≤
              C * (N : ℝ) ^ η * transcostBound row N +
                m7ScoreTinyPart α T f χ row flow n s N)) := by
    filter_upwards [hfields.integrable_LT, hfields.intervalIntegrable_LT,
      hfields.bad_bound, hfields.tiny_bound, hfields.good_bound]
      with n hInt hIInt hBad hTiny hGood
    intro flow hflow
    refine ⟨?_, ?_, hBad flow hflow, hTiny flow hflow, hGood flow hflow⟩
    · filter_upwards [hInt flow hflow] with N hIntN
      intro s hs i j hij u hu
      exact hIntN s hs i j hij u hu
    · filter_upwards [hIInt flow hflow] with N hN
      intro s hs i j hij
      exact hN s hs i j hij
  obtain ⟨n₀, h⟩ := eventually_atTop.1 hev
  have hn3 : 3 ≤ max n₀ 3 := le_max_right _ _
  refine ⟨max n₀ 3, hn3, fun n hn flow hflow η hη => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hInt, hIInt, hBad, hTiny, hGood⟩ := h n hn0 flow hflow
  -- Split of `cut_transcost` along the one-row good event.
  have hbase : BaseProfile α T f := hf.toBaseProfile
  have hsplit : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      cut_transcost flow f (velocityScore f) χ row n N s =
        m7ScoreGoodPart α T f χ row flow n s N +
          m7ScoreBadPart α T f χ row flow n s N := by
    filter_upwards [hInt, hIInt, eventually_ge_atTop (1 : ℕ)] with N hIntN hIIntN hN1
    intro s hs
    exact m7_cut_transcost_split (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hbase hα hχ hrow hs hN1 (fun i j hij => hIntN s hs i j hij)
      (fun i j hij => hIIntN s hs i j hij)
  obtain ⟨Cg, hCg0, hGoodN⟩ := hGood (η / 2) (by positivity)
  obtain ⟨Ct, hCt0, hTinyN⟩ := hTiny (η / 2) (by positivity)
  obtain ⟨Cb, hCb0, hBadN⟩ := hBad (η / 2) (by positivity)
  have hTBnonneg : ∀ᶠ N : ℕ in atTop, 0 ≤ transcostBound row N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1
    exact S11.transcostBound_nonneg row hrow hN1
  refine ⟨Cg + Ct + Cb, add_nonneg (add_nonneg hCg0 hCt0) hCb0, ?_⟩
  filter_upwards [hsplit, hGoodN, hTinyN, hBadN, hTBnonneg,
      eventually_ge_atTop (1 : ℕ)] with N hNs hNg hNt hNb hTB0 hN1
  intro s hs
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpow_le : (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η := by
    refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
    linarith
  have hCtot0 : 0 ≤ Cg + Ct + Cb := add_nonneg (add_nonneg hCg0 hCt0) hCb0
  have hη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc cut_transcost flow f (velocityScore f) χ row n N s
      = m7ScoreGoodPart α T f χ row flow n s N +
          m7ScoreBadPart α T f χ row flow n s N := hNs s hs
    _ ≤ (Cg * (N : ℝ) ^ (η / 2) * transcostBound row N +
            m7ScoreTinyPart α T f χ row flow n s N) +
          Cb * (N : ℝ) ^ (η / 2) * transcostBound row N := by
        linarith [hNg s hs, hNb s hs]
    _ ≤ (Cg * (N : ℝ) ^ (η / 2) * transcostBound row N +
            Ct * (N : ℝ) ^ (η / 2) * transcostBound row N) +
          Cb * (N : ℝ) ^ (η / 2) * transcostBound row N := by
        linarith [hNt s hs]
    _ ≤ (Cg * (N : ℝ) ^ η * transcostBound row N +
            Ct * (N : ℝ) ^ η * transcostBound row N) +
          Cb * (N : ℝ) ^ η * transcostBound row N := by
        have h1 : Cg * (N : ℝ) ^ (η / 2) * transcostBound row N ≤
            Cg * (N : ℝ) ^ η * transcostBound row N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hCg0) hTB0
        have h2 : Ct * (N : ℝ) ^ (η / 2) * transcostBound row N ≤
            Ct * (N : ℝ) ^ η * transcostBound row N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hCt0) hTB0
        have h3 : Cb * (N : ℝ) ^ (η / 2) * transcostBound row N ≤
            Cb * (N : ℝ) ^ η * transcostBound row N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hCb0) hTB0
        linarith
    _ = (Cg + Ct + Cb) * (N : ℝ) ^ η * transcostBound row N := by ring

/-- Global form: if the five numbered-job fields hold for every score trial,
then `cut_transcost_input` follows. -/
theorem m7_cut_transcost_input_from_fields
    (hfields : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ},
      IsRieszExponent α → StrongProfile α T f →
      ∀ (row : ScalesRow), IsSignScaleRow row → (row.d : ℝ) ≤ 2 - α →
      ∀ (χ : ℝ → ℝ), SmoothCutoff χ → M7ScoreCutFields α T f χ row) :
    cut_transcost_input := by
  intro α T f hα hf row hrow hd χ hχ
  exact m7_cut_transcost_input_of_fields hα hf hrow hd hχ
    (hfields hα hf row hrow hd χ hχ)

end RieszChaos.ProofsB.S11Migrate.M7
