module

public import RieszChaos.ProofsB.CutAssembly.CutTransportDefs
public import RieszChaos.ProofsB.Cut.TrialTransfer
public import RieszChaos.ProofsB.S11Main02

/-!
# General-`D` transport input and final `cut_transport_at` assembly

This module is the final assembly step for `eq:transcost` in the general
symbol/density form of ORDERS 20:50 and 21:06.  The symbol `D.a N`, the law
`D.F N` and the generating profile `D.g` (whose clamped flow generates the
predictions) are those of an arbitrary `D : CutTrial`, and every loss is
polynomial in a subpolynomial parameter `K_N` (`K_N ≤ C_η N^η` for every
`η > 0`); no fixed-power loss is used.

`CutTransportField D K` collects only the fields consumed by the final
good + tail + bad assembly; they are the numbered-job inputs of the
transport campaign:

* m1 -- `m1_good_meas` (one-row good-event measurability; the one-row shape
  of the good event itself is built into `cutGoodPart`/`cutBadPart` and the
  split lemma of `CutTransportDefs`);
* m2 -- score-specific unconditional LT fields; used by the score packaging
  of m7 (`cut_transcost_input`), consumed here through `cut_transport_score`
  in `cut_transport_rows_of_score_and_general`;
* m3 -- `m3_integrable_LT` and `m3_intervalIntegrable_LT` (general-`D` LT
  regularity and the good/bad split inner integrals, uniform in `s`);
* m4 -- `m4_bad_bound` (general-`D` bad-part bound from the crude majorant,
  moment and one-row bad probability);
* m5 -- `m5_tail_bound` (the `N^{-100}|Δ|` tail) and the actual-path
  `trpred` part of `m5_m6_good_bound`;
* m6 -- the uniform `row_mean`/row-background part of `m5_m6_good_bound`;
* m7 -- score `S11Input`/`cut_transcost_input` packaging, consumed via the
  already-present `cut_transport_score` (not duplicated here).

The assembly theorem `cut_transport_at_of_field` proves `cut_transport_at D`
from `CutTransportField D K` and the subpolynomial growth of `K`, by the
good + tail + bad split of `cut_transcost`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutAssembly

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-! ## The numbered-job transport input for an arbitrary `D : CutTrial` -/

/-- The exact fields consumed by the final good + tail + bad assembly for
`cut_transport_at D`, in the general symbol/density form with the separate
symbol `D.a N`, law `D.F N` and generating profile `D.g`, and a
`K = K_N`-polynomial loss on the right-hand side.

The fields are the numbered-job outputs (m1/m3/m4/m5/m6) for the trial `D`:

* `m1_good_meas` -- m1: measurability of the one-row good event, uniform
  in `s` (eventually in `N`);
* `m3_integrable_LT` -- m3: pointwise `Z`-integrability of the cut LT
  integrand, uniform in `s`;
* `m3_intervalIntegrable_LT` -- m3: interval-integrability in `u` of the
  good and bad split inner integrals, uniform in `s`;
* `m4_bad_bound` -- m4: the bad part is `O_*(transcostBound)` with a
  `K`-polynomial loss;
* `m5_tail_bound` -- m5: the `N^{-100}|Δ|` tail is `O_*(transcostBound)`
  with a `K`-polynomial loss;
* `m5_m6_good_bound` -- m1/m5/m6 good-part estimate before the tail: the
  good part is bounded by a `K`-polynomial multiple of
  `N^η transcostBound` plus the tail `cutTinyPart`.

Every constant is chosen before `∀ᶠ N, ∀ s ∈ [0,T]`; the exponent `η` is
arbitrary, so no fixed-power loss occurs. -/
structure CutTransportField (D : CutTrial) (K : ℕ → ℝ) : Prop where
  /-- m1: one-row good-event measurability, uniform in `s`. -/
  m1_good_meas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
    MeasurableSet {Z : Config N |
      PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
  /-- m3: pointwise integrability in `Z` of the general-`D` cut LT
  integrand, uniform in `s`. -/
  m3_integrable_LT : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          (productLaw (D.F N) s N)
  /-- m3: interval-integrability in `u` of the good and bad split inner
  integrals of `cut_LT`, uniform in `s`. -/
  m3_intervalIntegrable_LT : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N)
  /-- m4: bad-part bound with a `K`-polynomial loss, uniform in `s`. -/
  m4_bad_bound : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutBadPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N
  /-- m5: tiny-tail bound with a `K`-polynomial loss, uniform in `s`. -/
  m5_tail_bound : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutTinyPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N
  /-- m1/m5/m6: good-part estimate before the tiny tail, with a
  `K`-polynomial loss, uniform in `s`. -/
  m5_m6_good_bound : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N

/-- The general-`D` transport input: some subpolynomial `K_N` for which all
numbered-job fields of `CutTransportField D K` hold. -/
def CutTransportInput (D : CutTrial) : Prop :=
  ∃ K : ℕ → ℝ, SubpolyBound K ∧ CutTransportField D K

/-! ## Good + tail + bad assembly -/

/-- Final general-`D` assembly: the good part (before the tiny tail), the
tiny tail and the bad part bound `cut_transcost` with `K_N`-polynomial losses,
and the m3 integrability fields split `cut_transcost` along the one-row good
event. -/
theorem cut_transport_at_of_field (D : CutTrial) (K : ℕ → ℝ)
    (hK : SubpolyBound K) (h : CutTransportField D K) :
    cut_transport_at D := by
  unfold cut_transport_at cut_uniform
  have hsplit := cut_transcost_split_of_fields D h.m1_good_meas
    h.m3_integrable_LT h.m3_intervalIntegrable_LT
  filter_upwards [hsplit, h.m5_m6_good_bound, h.m5_tail_bound, h.m4_bad_bound]
    with n hsplitN hgoodN htailN hbadN
  intro η hη
  have hTBnonneg : ∀ᶠ N : ℕ in atTop, 0 ≤ transcostBound D.row N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1
    exact transcostBound_nonneg D.row D.hrow hN1
  -- Good part (before the tiny tail).
  obtain ⟨cg, hcg0, kg, hgoodN'⟩ := hgoodN (η / 2) (by positivity)
  obtain ⟨Cg, hCg0, hgood_b⟩ :=
    absorb_poly_K (η := η) hK hη hcg0 kg hTBnonneg hgoodN'
  -- Tiny tail.
  obtain ⟨ct, hct0, kt, htailN'⟩ := htailN (η / 2) (by positivity)
  have htail_zero : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cutTinyPart D n s N ≤
        ct * (K N + 1) ^ kt * (N : ℝ) ^ (η / 2) * transcostBound D.row N + 0 := by
    filter_upwards [htailN'] with N hN
    intro s hs
    rw [add_zero]
    exact hN s hs
  obtain ⟨Ct, hCt0, htail_b⟩ :=
    absorb_poly_K (η := η) (T := fun _ _ => (0 : ℝ)) hK hη hct0 kt hTBnonneg htail_zero
  have htail_f : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cutTinyPart D n s N ≤ Ct * (N : ℝ) ^ η * transcostBound D.row N := by
    filter_upwards [htail_b] with N hN
    intro s hs
    have := hN s hs
    simpa using this
  -- Bad part.
  obtain ⟨cb, hcb0, kb, hbadN'⟩ := hbadN (η / 2) (by positivity)
  have hbad_zero : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cutBadPart D n s N ≤
        cb * (K N + 1) ^ kb * (N : ℝ) ^ (η / 2) * transcostBound D.row N + 0 := by
    filter_upwards [hbadN'] with N hN
    intro s hs
    rw [add_zero]
    exact hN s hs
  obtain ⟨Cb, hCb0, hbad_b⟩ :=
    absorb_poly_K (η := η) (T := fun _ _ => (0 : ℝ)) hK hη hcb0 kb hTBnonneg hbad_zero
  have hbad_f : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cutBadPart D n s N ≤ Cb * (N : ℝ) ^ η * transcostBound D.row N := by
    filter_upwards [hbad_b] with N hN
    intro s hs
    have := hN s hs
    simpa using this
  refine ⟨Cg + Ct + Cb, add_nonneg (add_nonneg hCg0 hCt0) hCb0, ?_⟩
  filter_upwards [hsplitN, hgood_b, htail_f, hbad_f, eventually_ge_atTop (1 : ℕ)]
    with N hNs hNg hNt hNb hN1
  intro s hs
  have hg := hNg s hs
  have ht := hNt s hs
  have hb := hNb s hs
  have hsp := hNs s hs
  calc cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s
      = cutGoodPart D n s N + cutBadPart D n s N := hsp
    _ ≤ (Cg * (N : ℝ) ^ η * transcostBound D.row N + cutTinyPart D n s N) +
          Cb * (N : ℝ) ^ η * transcostBound D.row N := by linarith [hg, hb]
    _ ≤ (Cg * (N : ℝ) ^ η * transcostBound D.row N +
          Ct * (N : ℝ) ^ η * transcostBound D.row N) +
          Cb * (N : ℝ) ^ η * transcostBound D.row N := by linarith [ht]
    _ = (Cg + Ct + Cb) * (N : ℝ) ^ η * transcostBound D.row N := by ring

/-- The general-`D` transport input implies `cut_transport_at D`. -/
theorem cut_transport_at_of_input (D : CutTrial) (h : CutTransportInput D) :
    cut_transport_at D := by
  obtain ⟨K, hK, hF⟩ := h
  exact cut_transport_at_of_field D K hK hF


/-- Unbundled form of the numbered-job input: if the m1/m3/m4/m5/m6 fields
are available with plain `∀ η > 0, ∃ C` constants (the `K = 0, k = 0` case
of `CutTransportField`), then `cut_transport_at D` holds directly. -/
theorem cut_transport_at_of_plain
    (D : CutTrial)
    (hgood_meas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      MeasurableSet {Z : Config N |
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z})
    (hInt : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          (productLaw (D.F N) s N))
    (hIInt : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ (i j : Fin N), i ≠ j →
        IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
            goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
        IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
            (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N))
    (hbad : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutBadPart D n s N ≤ C * (N : ℝ) ^ η * transcostBound D.row N)
    (htail : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutTinyPart D n s N ≤ C * (N : ℝ) ^ η * transcostBound D.row N)
    (hgood : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          C * (N : ℝ) ^ η * transcostBound D.row N + cutTinyPart D n s N) :
    cut_transport_at D := by
  have hK0 : SubpolyBound (fun _ : ℕ => (0 : ℝ)) :=
    { nonneg := fun _ => le_rfl
      growth := fun η hη => by
        refine ⟨0, le_rfl, ?_⟩
        filter_upwards with N
        simp }
  refine cut_transport_at_of_field D (fun _ : ℕ => (0 : ℝ)) hK0 ?_
  refine ⟨hgood_meas, hInt, hIInt, ?_, ?_, ?_⟩
  · filter_upwards [hbad] with n hn
    intro η hη
    obtain ⟨c, hc, hN⟩ := hn η hη
    exact ⟨c, hc, 0, by simpa using hN⟩
  · filter_upwards [htail] with n hn
    intro η hη
    obtain ⟨c, hc, hN⟩ := hn η hη
    exact ⟨c, hc, 0, by simpa using hN⟩
  · filter_upwards [hgood] with n hn
    intro η hη
    obtain ⟨c, hc, hN⟩ := hn η hη
    exact ⟨c, hc, 0, by simpa using hN⟩

/-- All general trials follow from their numbered-job transport inputs, and
the score trial is specialized through the already-present
`cut_transport_score` (from `cut_transcost_input`), not reproved here. -/
theorem cut_transport_rows_of_score_and_general
    (hscore : cut_transcost_input)
    (hgen : ∀ D : CutTrial, ¬ cut_is_score D → CutTransportInput D) :
    cut_transport_rows := by
  intro D
  by_cases hD : cut_is_score D
  · exact cut_transport_score hscore D hD
  · exact cut_transport_at_of_input D (hgen D hD)

end RieszChaos.ProofsB.CutAssembly
