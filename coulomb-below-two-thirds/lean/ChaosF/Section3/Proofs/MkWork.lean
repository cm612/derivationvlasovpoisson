module

public import ChaosF.Section3.Proofs.MkDataA

/-! # Part F, Section 3: the work fields of `Sparse.Given` from `Work.FixedBounds` (FILE MkWork, prefix `mw_`)

The fields `fast`, `work`, `triple` of `Sparse.Given` are the estimates `Work.FixedBounds` after the reindexing of the pairs `i < l`
into the filters of `Sparse.Given` (`Finset.sum_filter`), with `s² = q/ε` (`Real.sq_sqrt`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Reindexing of one inner sum: the pairs `j > i` with `U ≤ |w_ij|` (the filter of `Sparse.Given.fast`) against the summand of `Work.pairs`. -/
lemma mw_inner_fast (ζ : ℝ → ℝ) (ε U : ℝ) (A : Finset (Fin N)) (Z : Config N) (i : Fin N) :
    ∑ j ∈ A.filter (fun j => i < j ∧ U ≤ ‖(Z i).2 - (Z j).2‖), Sparse.pairF ζ ε Z i j * ‖(Z i).2 - (Z j).2‖ =
      ∑ l ∈ A.filter (fun l => i < l),
        (if U ≤ ‖(Z i).2 - (Z l).2‖ then Sparse.pairF ζ ε Z i l * ‖(Z i).2 - (Z l).2‖ else 0) := by
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : U ≤ ‖(Z i).2 - (Z j).2‖ <;> simp [h1, h2]

/-- The fast pairs of `Work.FixedBounds`, in the form of `Sparse.Given.fast` (with `s² = q/ε`). -/
lemma mw_fast (P : Work.Pars) (ζ : ℝ → ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf Λ : ℝ) (hε : 0 < P.ε)
    (hFB : Work.FixedBounds ζ P A γ tf Λ) :
    ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ P.U ≤ ‖(γ t i).2 - (γ t j).2‖),
      Sparse.pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ Λ * P.k ^ 2 * (charge N / P.ε) := by
  have hint : (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ P.U ≤ ‖(γ t i).2 - (γ t j).2‖),
      Sparse.pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) = Work.pairs (fun _ => A) tf
        (fun u i l => if P.U ≤ ‖(γ u i).2 - (γ u l).2‖ then Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖ else 0) := by
    unfold Work.pairs
    refine intervalIntegral.integral_congr ?_
    intro t _
    exact Finset.sum_congr rfl fun i _ => mw_inner_fast ζ P.ε P.U A (γ t) i
  have hs : Work.s P N ^ 2 = charge N / P.ε := by
    unfold Work.s
    exact Real.sq_sqrt (div_nonneg (sv_charge_nonneg N) hε.le)
  have h := hFB.fast
  rw [hs] at h
  rw [hint]
  exact h

/-- The work bound of `Work.FixedBounds`, in the form of `Sparse.Given.work`. -/
lemma mw_work (P : Work.Pars) (ζ : ℝ → ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf Λ : ℝ)
    (hFB : Work.FixedBounds ζ P A γ tf Λ) :
    ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      Sparse.pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ Λ * P.k ^ 2 * P.U * Real.sqrt (charge N / P.ε) :=
  hFB.work

/-- **The three work fields** of `Sparse.Given` from `Work.FixedBounds`, with the constant `K ≥ Λ`. -/
lemma mw_three (P : Work.Pars) (ζ : ℝ → ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf Λ K : ℝ)
    (hFB : Work.FixedBounds ζ P A γ tf Λ) (hε : 0 < P.ε) (hU : 0 ≤ P.U) (hΛ : Λ ≤ K) :
    (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ P.U ≤ ‖(γ t i).2 - (γ t j).2‖),
      Sparse.pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ K * P.k ^ 2 * (charge N / P.ε)) ∧
    (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      Sparse.pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ K * P.k ^ 2 * P.U * Real.sqrt (charge N / P.ε)) ∧
    (∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ l ∈ A.erase i,
      Sparse.pairF ζ P.ε (γ t) i l * Sparse.mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) ≤ K * P.k ^ 2 * P.U) := by
  have hk2 : 0 ≤ P.k ^ 2 := sq_nonneg _
  have hX : 0 ≤ charge N / P.ε := div_nonneg (sv_charge_nonneg N) hε.le
  refine ⟨?_, ?_, ?_⟩
  · refine (mw_fast P ζ A γ tf Λ hε hFB).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hk2) hX
  · refine (mw_work P ζ A γ tf Λ hFB).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hk2) hU) (Real.sqrt_nonneg _)
  · refine hFB.triple.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hk2) hU

end Proofs

end ChaosF
