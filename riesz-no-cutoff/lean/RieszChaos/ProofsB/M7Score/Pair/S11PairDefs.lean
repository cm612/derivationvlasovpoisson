module

public import RieszChaos.ProofsB.M7Score.Pair.S11Assembly02

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.S10.Corrected.Defs

public import RieszChaos.ProofsB.Cut.CutMicroRows

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.S11Assembly
public import RieszChaos.ProofsB.S11DetBound
public import RieszChaos.ProofsB.M7Score.Pair.S11TermsSwap

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m7sc_intervalIntegral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Set.Icc a b, f u = g u) :
    ∫ u in a..b, f u = ∫ u in a..b, g u := by
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hab]
  exact h

lemma m7sc_goodTerm_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A : Config N → ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (hA : ∀ Z, 0 ≤ A Z) (Z : Config N) :
    0 ≤ RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z := by
  unfold RieszChaos.ProofsB.S11RowMigrate.goodTermRow
  refine mul_nonneg (goodIndRow_mem_Icc Z).1 ?_
  refine mul_nonneg (m7sc_oneMinus_mem_Icc hχ row hN hu.1 i j Z).1 ?_
  exact mul_nonneg (derivFactor_nonneg (row := row) hN hu.1 _) (hA Z)

lemma m7sc_goodTinyTerm_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N) :
    0 ≤ RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z := by
  unfold RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow
  refine mul_nonneg (goodIndRow_mem_Icc Z).1 ?_
  refine mul_nonneg (derivFactor_nonneg (row := row) hN hu.1 _) ?_
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)

lemma m7sc_norm_rieszKernel_pos_sub_swap (α : ℝ) (z z' : Phase) :
    ‖rieszKernel α (position z - position z')‖ =
      ‖rieszKernel α (position z' - position z)‖ := by
  have h : position z - position z' = -(position z' - position z) := by abel
  rw [h, rieszKernel_neg, norm_neg]

lemma m7sc_bareWeight_integrable
    {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    (hprob : IsProbabilityMeasure (productLaw f s N))
    {ci : Config N → Fin N → ℝ} (bound : ℝ) (j p : Fin N)
    (hci : ∀ Z q, 0 ≤ ci Z q) (hcimeas : ∀ q, Measurable (fun Z : Config N => ci Z q))
    (hbound : 0 ≤ bound) :
    Integrable (fun Z : Config N => bareWeight ci bound j p Z) (productLaw f s N) := by
  haveI := hprob
  have hmeas := m7sc_bareWeight_measurable ci bound j p hcimeas
  refine Integrable.of_bound hmeas.aestronglyMeasurable bound ?_
  filter_upwards with Z
  have hmem := m7sc_bareWeight_mem_Icc ci bound j p Z (hci Z) hbound
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-! ## Fixed-`N` abbreviations for the pair sums -/

noncomputable def m7sc_pairBr (row : ScalesRow) (N : ℕ) : ℝ :=
  (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
    (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹

noncomputable def m7sc_pairBsrc (row : ScalesRow) (N : ℕ) (η0 Cm1u Cs : ℝ) : ℝ :=
  1640 * Cm1u * Cs * (N : ℝ) ^ (2 * η0) *
    signRstar row N ^ (row.d : ℝ) * signB row N ^ (1 + (row.d : ℝ)) *
    signm row N ^ 2

noncomputable def m7sc_pairBsoft (row : ScalesRow) (N : ℕ) (η0 Cm1u Cbg : ℝ) : ℝ :=
  2 * Cm1u * Cbg * (N : ℝ) ^ (2 * η0) *
    signRstar row N ^ (row.d : ℝ) * (signH row N) ^ 2 * m7sc_pairBr row N

noncomputable def m7sc_pairBbare (row : ScalesRow) (N : ℕ) (η0 η1 Cm1w Cbare Cr : ℝ) : ℝ :=
  Cm1w * Cbare * Cr * (N : ℝ) ^ (2 * η0 + η1) *
    signRstar row N ^ (row.d : ℝ) * (signH row N) ^ (row.d : ℝ) / (N : ℝ)


end RieszChaos.ProofsB.S11
