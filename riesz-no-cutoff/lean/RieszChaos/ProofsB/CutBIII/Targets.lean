module

public import RieszChaos.ProofsB.CutBIII.TrialMain
public import RieszChaos.ProofsB.S3.MixGoodMain
public import RieszChaos.ProofsB.CutAssembly.CutTransportInput

/-!
# Exact field-shape wrappers for m4 and m5

The recovered proofs `m4_bad_bound_of_cutTrial` (conditional on the named
`MixGoodRow D`) and `m5_tail_bound_of_cutTrial` are matched against the
frozen fields of `CutAssembly.CutTransportField`.  The accepted good-row
theorem `RieszChaos.ProofsB.mix_good_row` supplies `MixGoodRow D`
unconditionally, so `m4_bad_bound_of_cutTrial` needs no remaining
hypothesis, and `m5_tail_bound_of_cutTrial` was already unconditional.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-- The accepted c = 1 mixture good-row theorem proves the named B-I
hypothesis for every `CutTrial`. -/
theorem mixGoodRow_of_cutTrial (D : CutTrial) : MixGoodRow D :=
  mix_good_row D

/-- `m4_bad_bound` of `CutTransportField`, with no hypothesis beyond the
trial and the subpolynomial parameter. -/
theorem m4_bad_bound_field (D : CutTrial) (K : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          cutBadPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N :=
  m4_bad_bound_of_cutTrial D K (mixGoodRow_of_cutTrial D)

/-- `m5_tail_bound` of `CutTransportField`. -/
theorem m5_tail_bound_field (D : CutTrial) (K : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          cutTinyPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N :=
  m5_tail_bound_of_cutTrial D K

/-- Assemble a full `CutTransportField` from arbitrary proofs of the other
three fields and the two field-shape theorems above. -/
theorem cutTransportField_of_m4_m5 (D : CutTrial) (K : ℕ → ℝ)
    (m1_good_meas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      MeasurableSet {Z : Config N |
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z})
    (m3_integrable_LT : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            (productLaw (D.F N) s N))
    (m3_intervalIntegrable_LT : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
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
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N))
    (m5_m6_good_bound : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          cutGoodPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
              cutTinyPart D n s N) :
    CutTransportField D K :=
  { m1_good_meas := m1_good_meas
    m3_integrable_LT := m3_integrable_LT
    m3_intervalIntegrable_LT := m3_intervalIntegrable_LT
    m4_bad_bound := m4_bad_bound_field D K
    m5_tail_bound := m5_tail_bound_field D K
    m5_m6_good_bound := m5_m6_good_bound }

end RieszChaos.ProofsB.CutBIII
