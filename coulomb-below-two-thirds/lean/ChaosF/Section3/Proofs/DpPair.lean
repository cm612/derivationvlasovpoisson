module

public import ChaosF.Section3.Proofs.RegCross

/-! # Part F, Section 3: the single-pair bound for `displaced_recipients` (prefix `dp_`)

`dp_pair`: the impulse of one partner `j` of `i` over a window is at most `16π (charge/ε)/‖w₀‖`, where
`w₀` is the initial relative velocity of the marks; this is `rx_pair`, restated with the speed `U` in the plan. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Single-pair bound with a lower bound `U` on the initial relative speed. -/
lemma dp_pair {n : ℕ} (hC : ChaosData T pad Cf cf f) (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (i j : Fin n) (hi : t₂ ≤ H.entry D i)
    (U : ℝ) (hU : sc eUm n ≤ U) (hUp : 0 < U) (hw : U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) :
    ∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0) ≤
      16 * Real.pi * (charge n / D.ε) / U := by
  have hw' : sc eUm n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := le_trans hU hw
  have h := rx_pair hC hn hsm D H hH hD hpad ht₁ h12 h2 i j hi hw'
  have hε : 0 < D.ε := block_eps_pos D hn
  have hq : 0 ≤ 16 * Real.pi * (charge n / D.ε) :=
    mul_nonneg (by positivity) (div_nonneg (by unfold RepulsiveChaos.charge; positivity) hε.le)
  exact h.trans (div_le_div_of_nonneg_left hq hUp hw)

end ChaosF.Proofs
