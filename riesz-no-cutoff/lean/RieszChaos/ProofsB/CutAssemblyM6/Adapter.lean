module

public import RieszChaos.ProofsB.CutAssembly.CutTransportInput
public import RieszChaos.ProofsB.S3.MixGoodConstMain

/-!
# `CutTransportField` assembly contract and downstream adapters

This module is the downstream-closure layer for the B-III campaign.  It does
not reprove any analytic field.  It

* records the five B-III field shapes (`m1_good_meas`, `m3_integrable_LT`,
  `m3_intervalIntegrable_LT`, `m4_bad_bound`, `m5_tail_bound`) as `FiveFields`;
* packs them, together with the m6 `m5_m6_good_bound` field, into the frozen
  `CutTransportField`, and checks that packing definitionally against the
  frozen field types;
* discharges the `MixGoodRow` hypothesis of m4 from the arbitrary-constant
  good-row theorem `mix_good_const` at `c = 1`;
* records that the five field shapes may be instantiated at any `K`, in
  particular at `K = 0` where `SubpolyBound` is trivial;
* derives the exact downstream interfaces consumed by the cut-microscopic
  assembly: `cut_transport_at D`, `cut_transport_rows`, and
  `∀ D, ¬ cut_is_score D → cut_transport_at D` (the `htransport` argument of
  `cut_micro_mixture` and `cut_micro_of_sign`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutAssemblyM6

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-! ## The exact field shapes -/

/-- The accepted `c = 1` mix-good-row hypothesis, with the exact quantifier
order of `mix_good_row`. -/
abbrev M6MixGoodRow (D : CutTrial) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
    (productLaw (D.F N) s N).real
      {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
      (N : ℝ) ^ (-A)

/-- The frozen `m1_good_meas` shape. -/
abbrev M6M1GoodMeas (D : CutTrial) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
    MeasurableSet {Z : Config N |
      PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}

/-- The frozen `m3_integrable_LT` shape. -/
abbrev M6M3IntegrableLT (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          (productLaw (D.F N) s N)

/-- The frozen `m3_intervalIntegrable_LT` shape. -/
abbrev M6M3IntervalIntegrableLT (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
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

/-- The frozen `m4_bad_bound` shape. -/
abbrev M6M4BadBound (D : CutTrial) (K : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutBadPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N

/-- The frozen `m5_tail_bound` shape. -/
abbrev M6M5TailBound (D : CutTrial) (K : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutTinyPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N

/-- The frozen m6 `m5_m6_good_bound` shape (the sixth `CutTransportField`
field, supplied outside the B-III campaign). -/
abbrev M6M5M6GoodBound (D : CutTrial) (K : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N

/-! ## The five-field package -/

/-- The five exact B-III target fields for a trial `D` and loss parameter
`K`. -/
structure FiveFields (D : CutTrial) (K : ℕ → ℝ) : Prop where
  /-- m1: one-row good-event measurability, uniform in `s`. -/
  m1_good_meas : M6M1GoodMeas D
  /-- m3: pointwise `Z`-integrability of the cut LT integrand. -/
  m3_integrable_LT : M6M3IntegrableLT D
  /-- m3: interval-integrability in `u` of the good/bad split. -/
  m3_intervalIntegrable_LT : M6M3IntervalIntegrableLT D
  /-- m4: bad-part bound with a `K`-polynomial loss. -/
  m4_bad_bound : M6M4BadBound D K
  /-- m5: tiny-tail bound with a `K`-polynomial loss. -/
  m5_tail_bound : M6M5TailBound D K

/-- Recover the five B-III fields from a full frozen `CutTransportField`. -/
theorem m6_fiveFields_of_cutTransportField {D : CutTrial} {K : ℕ → ℝ}
    (h : CutTransportField D K) : FiveFields D K :=
  { m1_good_meas := h.m1_good_meas
    m3_integrable_LT := h.m3_integrable_LT
    m3_intervalIntegrable_LT := h.m3_intervalIntegrable_LT
    m4_bad_bound := h.m4_bad_bound
    m5_tail_bound := h.m5_tail_bound }

/-- Assemble the frozen `CutTransportField` from the five B-III fields and
the m6 good-part field.  Type checking of this definition compares the
`FiveFields` shapes with the frozen structure fields. -/
theorem m6_cutTransportField_of_five {D : CutTrial} {K : ℕ → ℝ}
    (h : FiveFields D K) (hgood : M6M5M6GoodBound D K) :
    CutTransportField D K :=
  { m1_good_meas := h.m1_good_meas
    m3_integrable_LT := h.m3_integrable_LT
    m3_intervalIntegrable_LT := h.m3_intervalIntegrable_LT
    m4_bad_bound := h.m4_bad_bound
    m5_tail_bound := h.m5_tail_bound
    m5_m6_good_bound := hgood }

/-- `CutTransportInput` from the five B-III fields and the m6 field, with a
supplied subpolynomial `K`. -/
theorem m6_cutTransportInput_of_five (D : CutTrial) (K : ℕ → ℝ)
    (hK : SubpolyBound K) (h : FiveFields D K)
    (hgood : M6M5M6GoodBound D K) : CutTransportInput D :=
  ⟨K, hK, m6_cutTransportField_of_five h hgood⟩

/-! ## Discharging the m4 mix-good-row hypothesis -/

/-- `mix_good_const` at `c = 1` proves the accepted `MixGoodRow` hypothesis
unconditionally for every trial. -/
theorem m6_mixGoodRow (D : CutTrial) : M6MixGoodRow D :=
  mix_good_const D 1 (by norm_num)

/-- Eliminate a `MixGoodRow` hypothesis from any statement. -/
theorem m6_discharge_mixGoodRow {D : CutTrial} {P : Prop}
    (f : M6MixGoodRow D → P) : P :=
  f (m6_mixGoodRow D)

/-! ## `K = 0` and theorem-interface assembly -/

/-- The zero sequence is a valid subpolynomial parameter `K_N`. -/
theorem m6_subpolyBound_zero : SubpolyBound (fun _ : ℕ => (0 : ℝ)) :=
  { nonneg := fun _ => le_rfl
    growth := fun η hη => by
      refine ⟨0, le_rfl, ?_⟩
      filter_upwards with N
      simp }

/-- Interface checklist: the five exact B-III field shapes for arbitrary
`D` and arbitrary `K`, assembled into `FiveFields`.  `h4` is the m4 theorem
conditional on the mix-good-row body, discharged here by `m6_mixGoodRow`;
all other fields are unconditional. -/
theorem m6_fiveFields_of_theorems
    (h1 : ∀ D : CutTrial, M6M1GoodMeas D)
    (hInt : ∀ D : CutTrial, M6M3IntegrableLT D)
    (hIInt : ∀ D : CutTrial, M6M3IntervalIntegrableLT D)
    (h4 : ∀ (D : CutTrial) (K : ℕ → ℝ), M6MixGoodRow D → M6M4BadBound D K)
    (h5 : ∀ (D : CutTrial) (K : ℕ → ℝ), M6M5TailBound D K)
    (D : CutTrial) (K : ℕ → ℝ) : FiveFields D K where
  m1_good_meas := h1 D
  m3_integrable_LT := hInt D
  m3_intervalIntegrable_LT := hIInt D
  m4_bad_bound := h4 D K (m6_mixGoodRow D)
  m5_tail_bound := h5 D K

/-- `K = 0` specialization of `m6_fiveFields_of_theorems`. -/
theorem m6_fiveFields_zero_of_theorems
    (h1 : ∀ D : CutTrial, M6M1GoodMeas D)
    (hInt : ∀ D : CutTrial, M6M3IntegrableLT D)
    (hIInt : ∀ D : CutTrial, M6M3IntervalIntegrableLT D)
    (h4 : ∀ (D : CutTrial) (K : ℕ → ℝ), M6MixGoodRow D → M6M4BadBound D K)
    (h5 : ∀ (D : CutTrial) (K : ℕ → ℝ), M6M5TailBound D K)
    (D : CutTrial) : FiveFields D 0 :=
  m6_fiveFields_of_theorems h1 hInt hIInt h4 h5 D 0

/-! ## Downstream cut-transport adapters -/

/-- `cut_transport_at D` from the five B-III fields, the m6 field and a
subpolynomial `K`. -/
theorem m6_cut_transport_at_of_five (D : CutTrial) (K : ℕ → ℝ)
    (hK : SubpolyBound K) (hfive : FiveFields D K)
    (hgood : M6M5M6GoodBound D K) : cut_transport_at D :=
  cut_transport_at_of_field D K hK (m6_cutTransportField_of_five hfive hgood)

/-- `cut_transport_at D` from the five B-III fields and the m6 field at
`K = 0`. -/
theorem m6_cut_transport_at_of_five_zero (D : CutTrial)
    (hfive : FiveFields D 0) (hgood : M6M5M6GoodBound D 0) :
    cut_transport_at D :=
  m6_cut_transport_at_of_five D 0 m6_subpolyBound_zero hfive hgood

/-- The exact `htransport` argument shape of `cut_micro_mixture` and
`cut_micro_of_sign`: `cut_transport_at D` for every non-score trial. -/
theorem m6_transport_of_not_score_of_five
    (hfive : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ FiveFields D K ∧ M6M5M6GoodBound D K) :
    ∀ D : CutTrial, ¬ cut_is_score D → cut_transport_at D := by
  intro D _
  obtain ⟨K, hK, hf, hgood⟩ := hfive D
  exact m6_cut_transport_at_of_five D K hK hf hgood

/-- `K = 0` version of `m6_transport_of_not_score_of_five`. -/
theorem m6_transport_of_not_score_of_five_zero
    (hfive : ∀ D : CutTrial, FiveFields D 0)
    (hgood : ∀ D : CutTrial, M6M5M6GoodBound D 0) :
    ∀ D : CutTrial, ¬ cut_is_score D → cut_transport_at D := by
  intro D _
  exact m6_cut_transport_at_of_five_zero D (hfive D) (hgood D)

/-- Score-ready row assembly: score trials through `cut_transport_score`,
every other trial through the five B-III fields and the m6 field. -/
theorem m6_cut_transport_rows_of_five
    (hscore : cut_transcost_input)
    (hfive : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ FiveFields D K ∧ M6M5M6GoodBound D K) :
    cut_transport_rows := by
  intro D
  by_cases hD : cut_is_score D
  · exact cut_transport_score hscore D hD
  · exact m6_transport_of_not_score_of_five hfive D hD

/-- `K = 0` version of `m6_cut_transport_rows_of_five`. -/
theorem m6_cut_transport_rows_of_five_zero
    (hscore : cut_transcost_input)
    (hfive : ∀ D : CutTrial, FiveFields D 0)
    (hgood : ∀ D : CutTrial, M6M5M6GoodBound D 0) :
    cut_transport_rows := by
  intro D
  by_cases hD : cut_is_score D
  · exact cut_transport_score hscore D hD
  · exact m6_cut_transport_at_of_five_zero D (hfive D) (hgood D)

/-- Uniform `cut_transport_rows` from the five B-III fields and the m6 field
on every trial, with no score packaging needed (the field shapes hold for
arbitrary `D`). -/
theorem m6_cut_transport_rows_of_five_all
    (hfive : ∀ D : CutTrial, ∃ K : ℕ → ℝ,
      SubpolyBound K ∧ FiveFields D K ∧ M6M5M6GoodBound D K) :
    cut_transport_rows := by
  intro D
  obtain ⟨K, hK, hf, hgood⟩ := hfive D
  exact m6_cut_transport_at_of_five D K hK hf hgood

end RieszChaos.ProofsB.CutAssemblyM6
