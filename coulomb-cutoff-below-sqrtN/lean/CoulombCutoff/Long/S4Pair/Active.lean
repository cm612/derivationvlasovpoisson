module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.Each

/-!
# rev3 §4.3: weights, the omitted set `𝒢` and `eq:active` (node B.4.8)

Realises L1209-1229: by Lemma `delete` (B.2.7) for `V/2` with threshold `D_0/4` there is a set `𝒢`
omitting `O(p)` labels (also both ends of pairs with `Z^* ≥ 1`) with `w_i = 1` on `𝒢` and
`∑_{i∈𝒢} V_{ik} ≤ D_0` at each sampled centre `k`; for `w_i > 0`, `eq:active`:
`∑_{j≠i}(|g^τ_{ij}| + |g^τ_{ji}|) ≼ D_0 τ M`, `∑_{k≠i}|C_{ik}| + q_i ≼ D_0 A_*`,
`J_i ≼ D_0 A_* m²/ε`; "for `h^τ` the first bound without `τ`"; "the same bounds hold for the pair
kernels summed over `i ∈ 𝒢` towards any sampled centre `k`".  (= rev4 A.S4.10, A.S4.12.)

Lean form: `PairFixedTimeShift` (rev4 `active_bound`, `goodSet_exists` shape), with the §3 objects
`C_{ik} = Y_{ik} + A_{ik}` (`aPair`), `q_i = 1 + B_i/m`, `J_i = jRow` (constant `Cb`).  The set `𝒢` is any
maximal row-good set (`IsMaximalRowGood`, defined by the row conditions of L1209-1215,
L1263-1266, L1420-1424); the conclusions hold for every such `𝒢` (so no choice function in the
statement).  `≼` carries `L^σ` and `D_0 = L^{κ/4}` is explicit.
Differs from the paper: "`D_0 A_*` for `∑|C_{ik}| + q_i`" is stated with `M` replaced exactly as
printed; the third clause of `IsRowGoodLong` (the `H_D` condition) is imposed here already
(L1420-1424), `σ` being the subpower of that condition.

Main declarations: `ActiveStatement`, `active_and_omission_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:active` and the omitted set** (rev3 L1209-1229; B.4.8). -/
def ActiveStatement : Prop :=
  PairFixedTimeShift fun N σ _ Cb _ _ CA e t Zn =>
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      ((𝒢ᶜ.card : ℕ) : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N ∧
      (∀ i ∈ 𝒢, e.weight N t Zn i = 1) ∧
      (∀ i, 0 < e.weight N t Zn i →
        ∑ j ∈ Finset.univ.erase i, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
            ‖e.gP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
        ∑ j ∈ Finset.univ.erase i, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ +
            ‖e.hP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
        ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ + e.qLab Cb N t Zn i ≤
          CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N) ∧
        e.Ji Cb N t Zn i ≤ CA * lScale N ^ σ *
          (D0Long e.κ N * AStarLong e.β e.κ N * mLong e.β e.κ N ^ 2 / cutoffScale e.β N)) ∧
      (∀ k, ∑ i ∈ 𝒢.erase k, (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
            ‖e.gP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N) ∧
        ∑ i ∈ 𝒢.erase k, (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn k)‖ +
            ‖e.hP N (tauLong e.β e.κ N) t (Zn k) (Zn i)‖) ≤
          CA * lScale N ^ σ * (D0Long e.κ N * MLong e.β N) ∧
        ∑ i ∈ 𝒢.erase k, ‖e.Cik N t Zn i k‖ ≤
          CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N))

/-- rev3 `eq:active` (L1209-1229; B.4.8). Route: Lemma `delete` (B.2.7), `eq:cap`, `eq:visit`. -/
theorem active_and_omission_long : ActiveStatement := by
  sorry

end CoulombCutoff
