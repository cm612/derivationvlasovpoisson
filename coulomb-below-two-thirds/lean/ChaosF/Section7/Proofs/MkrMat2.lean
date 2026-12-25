module

public import ChaosF.Section7.Proofs.MkrMat1

/-! # Marker matchings, probabilistic part (B): statement and helpers

The probabilistic input `mkr_probability_proof` (off a set of probability `e^{-ap}` for the coarse
marks, the coarse list `S` exists, and the number of contributing pairs and the sum of the weights
`bpair` over the pairs `q` separated from `p` (`mkr_sep`) are bounded) is in `MkrMat6.lean`. The restriction
to separated pairs is needed: pairs sharing a label with `p` have weight `1`, and their number is
not controlled by the bound. The matchings of part (A) are then assembled in
`MkrMatchings.lean`. -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6

variable {N : ℕ}

/-- The weight `b_{pq}` of two contributing pairs `p`, `q` (as in `bpair`, on the averaging interval). -/
noncomputable def mkr_bpair (F : Pred) (s : ℝ) (Zh : Config N) (p q : Fin N × Fin N) : ℝ :=
  ∑ l ∈ ({q.1, q.2} : Finset (Fin N)),
    (min 1 (F.Bw s Zh (Icc F.α F.θ) p.1 l) + min 1 (F.Bw s Zh (Icc F.α F.θ) p.2 l))

theorem mkr_bpair_nonneg (F : Pred) (s : ℝ) (Zh : Config N) (p q : Fin N × Fin N) :
    0 ≤ mkr_bpair F s Zh p q := by
  have hBw : ∀ (J : Set ℝ) (i k : Fin N), 0 ≤ F.Bw s Zh J i k := by
    intro J i k
    unfold Pred.Bw
    apply mul_nonneg
    · unfold charge scTau powScale
      positivity
    · apply integral_nonneg
      intro t
      unfold scRf powScale
      positivity
  unfold mkr_bpair
  exact Finset.sum_nonneg fun l _ => add_nonneg
    (le_min zero_le_one (hBw _ _ _)) (le_min zero_le_one (hBw _ _ _))

/-- The weights of the marker counts are nonnegative when `a'`, `h'` are. -/
theorem mkr_weights_nonneg (N : ℕ) (a' h' : ℝ) (ha : 0 ≤ a') (hh : 0 ≤ h') :
    0 ≤ (N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) + likelihoodScale N) ∧
    0 ≤ (N * ff N * (N * h' * scRf N ^ 2) * (scTau N ^ 2 * ff N * (N * h' * scRf N ^ 2))
      + likelihoodScale N) := by
  have hff : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk : 0 ≤ (N : ℝ) * h' * scRf N ^ 2 := mul_nonneg (mul_nonneg hN hh) (sq_nonneg _)
  have hnf : 0 ≤ (N : ℝ) * ff N := mul_nonneg hN hff
  constructor
  · exact add_nonneg (mul_nonneg (mul_nonneg hnf hk) (div_nonneg ha hτ)) hp
  · exact add_nonneg (mul_nonneg (mul_nonneg hnf hk)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hff) hk)) hp

/-- The parameters `a'`, `h'` of every case of `MarkCase` are nonnegative. -/
theorem mkr_case_nonneg {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ}
    {t₁ t₂ a' h' α h₀ : ℝ} (h : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    0 ≤ a' ∧ 0 ≤ h' := by
  cases h <;> constructor <;> (try simp only [scTau, scH, sch1, hMark, powScale]) <;> positivity

/-- Two contributing pairs are separated when their first endpoints lie in different components of
the coarse graph (then, as the endpoints are adjacent, the four labels lie in different components). -/
def mkr_sep (F : Pred) (s A : ℝ) (Zh : Config N) (p q : Fin N × Fin N) : Prop :=
  ¬ (F.cgraph s Zh A).Reachable p.1 q.1


end ChaosF.S7
