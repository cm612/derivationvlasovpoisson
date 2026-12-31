module

public import RieszChaos.ProofsB.CutM1.M3Final
public import RieszChaos.ProofsB.CutBIII.TrialMain
public import RieszChaos.ProofsB.CutBIII.TailBound
public import RieszChaos.ProofsB.S3.MixGoodConstMain
public import RieszChaos.ProofsB.CutAssembly.CutTransportInput

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.BIIIWrap

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.S11

/-- The named `MixGoodRow` hypothesis is discharged by the proved
arbitrary-constant good-row theorem at `c = 1`. -/
lemma mixGoodRow_of_trial (D : CutTrial) : CutBIII.MixGoodRow D := by
  intro A hA
  exact RieszChaos.ProofsB.mix_good_const D 1 (by norm_num) A hA

/-- `m1_good_meas` in the exact frozen field shape. -/
theorem m1_good_meas_trial (D : CutTrial) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      MeasurableSet {Z : Config N |
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} :=
  CutM1.m1_good_meas_of_trial D

/-- `m3_integrable_LT` in the exact frozen field shape. -/
theorem m3_integrable_LT_trial (D : CutTrial) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            (productLaw (D.F N) s N) :=
  CutM1.m1_m3_integrable_LT_trial D

/-- `m3_intervalIntegrable_LT` in the exact frozen field shape. -/
theorem m3_intervalIntegrable_LT_trial (D : CutTrial) :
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
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) :=
  CutM1.m1_m3_intervalIntegrable_LT_trial D

/-- `m4_bad_bound` in the exact frozen field shape, unconditional by the
proved good-row theorem. -/
theorem m4_bad_bound_trial (D : CutTrial) (K : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          cutBadPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N :=
  CutBIII.m4_bad_bound_of_cutTrial D K (mixGoodRow_of_trial D)

/-- `m5_tail_bound` in the exact frozen field shape. -/
theorem m5_tail_bound_trial (D : CutTrial) (K : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          cutTinyPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N :=
  CutBIII.m5_tail_bound_of_cutTrial D K

/-- The five B-III targets bundled in the frozen field order. -/
structure CutTransportFive (D : CutTrial) (K : ℕ → ℝ) : Prop where
  m1_good_meas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
    MeasurableSet {Z : Config N |
      PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
  m3_integrable_LT : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          (productLaw (D.F N) s N)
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
  m4_bad_bound : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutBadPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N
  m5_tail_bound : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutTinyPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N

/-- All five B-III fields, unconditionally, for every `D : CutTrial` and `K`. -/
theorem cutTransportFive_of_trial (D : CutTrial) (K : ℕ → ℝ) :
    CutTransportFive D K :=
  ⟨m1_good_meas_trial D, m3_integrable_LT_trial D,
    m3_intervalIntegrable_LT_trial D, m4_bad_bound_trial D K,
    m5_tail_bound_trial D K⟩

/-- Replacing the five B-III fields of any `CutTransportField D K` leaves a
`CutTransportField D K` (the frozen structure's other fields are untouched). -/
theorem cutTransportField_update_five (D : CutTrial) (K : ℕ → ℝ)
    (h : CutTransportField D K) : CutTransportField D K :=
  { h with
    m1_good_meas := m1_good_meas_trial D
    m3_integrable_LT := m3_integrable_LT_trial D
    m3_intervalIntegrable_LT := m3_intervalIntegrable_LT_trial D
    m4_bad_bound := m4_bad_bound_trial D K
    m5_tail_bound := m5_tail_bound_trial D K }

#print axioms mixGoodRow_of_trial
#print axioms m1_good_meas_trial
#print axioms m3_integrable_LT_trial
#print axioms m3_intervalIntegrable_LT_trial
#print axioms m4_bad_bound_trial
#print axioms m5_tail_bound_trial
#print axioms cutTransportFive_of_trial
#print axioms cutTransportField_update_five

end RieszChaos.ProofsB.BIIIWrap
