module

public import ChaosF.Section3.SparseDefs
public import ChaosF.Section3.Proofs.SparseFinal
public import ChaosF.Section3.Proofs.LnF
public import ChaosF.Section3.Proofs.LnE3

/-! # Part F, Section 3: the sparse part of the force integral, Lemma `ad:lemma` (L795-1216; nodes F-G2 to F-G5) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace Sparse

/-- **The local line action** (`ad:low`, `ad:hi`, `ad:mix`, L926-1080; nodes F-G3, F-G4), for one centre `c`, one size `V`, on an interval `[t₁,t₂]` inside
`[a, a + 3H]`, under the only information which the proof uses: on `[t₁,t₂)` the region `C_c` contains at most `C₀ L^m n` labels, and `s² n/V² ≤ N^{-ν}`.
`H` is the block length for the first family of tests and `H_V` for the second; the labels are those of the fixed set `A`.
Route: `ad:stress` for the smooth convex one-Lipschitz tests (transported coefficient `exp(-√(1+|z-c|²/V²)) h_i`, convexity defect, two integrations by parts), then the
2×2 determinant inequality of the line measure (Part D `Infra/Convex`), superadditivity of determinants, random grids, and Cauchy-Schwarz on dyadic shells. -/
theorem local_line_action (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν C₀ : ℝ) (hν : 0 < ν) (hC₀ : 0 < C₀) (m : ℕ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ε H V a t₁ t₂ n : ℝ,
      (∀ x ∈ ({ε, H, V, n} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ)) → H ≤ 1 →
      a ≤ t₁ → t₁ < t₂ → t₂ ≤ a + 3 * H → charge N / ε * n / V ^ 2 ≤ (N : ℝ) ^ (-ν) →
      ∀ (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), IsSystem ζ ε A t₁ t₂ γ f →
        (∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)) →
        (∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (m : ℝ) →
        ∀ c : Phase, (∀ t ∈ Ico t₁ t₂, ((near A H a t (bigRadius N V) c (γ t)).card : ℝ) ≤ C₀ * logScale N ^ m * n) →
          let b := budget c₀ ζ ε A H a V c γ f t₁ t₂
          let I := fun t => near A H a t (10 * V) c (γ t)
          let s := Real.sqrt (charge N / ε)
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).filter (fun j => i < j), pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
            C * logScale N ^ m' * s * V * b ^ 2 ∧
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
              pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤ C * logScale N ^ m' * s ^ 2 * b ^ 2 ∧
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).erase i, ∑ l ∈ (I t).erase i,
              mu (‖(γ t i).1 - (γ t j).1‖ / ε) * pairF ζ ε (γ t) i l) ≤ C * logScale N ^ m' * V * b ^ 2 :=
  ChaosF.Proofs.la_line_action hζ (ChaosF.Proofs.la_line_total hζ hν hC₀ m)

/-- **Lemma `ad:lemma`** (sparse part of the force integral): `D(L^C R_♭) ≪ k` for every fixed power `C`.
Route: `local_line_action` on the pieces of length one budget `n(V)` (`ad:sum`), the inequality `ad:iter`, iterated a fixed number of times. -/
theorem sparse_part (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (hν : 0 < ν) (hc : 0 < c) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (m mf : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m →
      ∀ tf ∈ Icc 0 (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
        Given ζ P A entry γ f tf C₀ m →
          sparseSum ζ P A entry γ tf (logScale N ^ mf * P.Rflat N) ≤ (N : ℝ) ^ (-c') * P.k :=
  ChaosF.Proofs.sf_sparse_part_of ζ hζ ν c C₀ C₁ hν hc hC₀ hC₁ m mf fun ν' C₀' h₁ h₂ m' => local_line_action ζ hζ ν' C₀' h₁ h₂ m'

end Sparse

end ChaosF
