module

public import CoulombCutoff.Long.S4Pair.Active

/-!
# rev3 §4.3: the derivative of the weights (node B.4.9)

Realises L1231-1254: `|\dot w_i| ≼ m⁻¹ + m M_1/ε + τ M_1/r_0`; for `w_i > 0` and `l ∈ {m, τ}`,
`|∑_{j≠i} w_j P^l_{ij}| ≼ D_0(1/(Nε) + b/(N r_0²)) + τ b + √(pτ/N) + p/(N b)` with `b = L^{-16}`
(notation clash with the cutoff `b` of §5, Q32); the product of the two is `≪ 1`; the derivative
vanishes off `O(p)` labels and `w_i = 0` implies `\dot w_i = 0`; hence the total cost
`∑_{i<j} 𝔇(w_i w_j)(P^τ_{ij} - P^m_{ij})` is `≪ p`.  (= rev4 A.S4.11.)

Lean form: `PairFixedTimeShift`; `\dot w_i = 𝔇_N w_i` is `PairEnv.DNew` along the shifted dynamics
(`d_i = velocityShift`, for `ev` solving `eq:res`), `𝔇(w_iw_j)` by the product rule (rev4
`Qfixed`).
Differs from the paper: "almost everywhere" is replaced by the Fréchet derivative `fderiv` (junk
value `0` where not differentiable; the statements are claims about its value); the vanishing
off `O(p)` labels is the clause `w_i = 0 → 𝔇 w_i = 0` together with `B.4.8`.

Main declarations: `blong`, `WeightDerivStatement`, `dot_weight_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The splitting scale `b = L^{-16}` of L1241 (not the cutoff `b` of §5). -/
noncomputable def blong (N : ℕ) : ℝ := lScale N ^ (-(16 : ℝ))

/-- **Derivative of the weights** (rev3 L1231-1254; B.4.9). -/
def WeightDerivStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      (∀ i, |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| ≤
        CA * lScale N ^ σ * ((mLong e.β e.κ N)⁻¹ +
          mLong e.β e.κ N * M1Long e.β N / cutoffScale e.β N +
          tauLong e.β e.κ N * M1Long e.β N / r0Long e.β e.κ N)) ∧
      (∀ i, e.weight N t Zn i = 0 → e.DNew N (fun s Y => e.weight N s Y i) t Zn ev = 0) ∧
      (∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ,
        (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
          CA * lScale N ^ σ *
            (D0Long e.κ N * (((N : ℝ) * cutoffScale e.β N)⁻¹ +
                blong N / ((N : ℝ) * r0Long e.β e.κ N ^ 2)) +
              tauLong e.β e.κ N * blong N +
              Real.sqrt (pLong e.β e.κ N * tauLong e.β e.κ N / N) +
              pLong e.β e.κ N / ((N : ℝ) * blong N))) ∧
      (∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ,
        (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| *
          |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
            CA * lScale N ^ (-c₁)) ∧
      |∑ i, ∑ j ∈ Finset.Ioi i,
          (e.DNew N (fun s Y => e.weight N s Y i) t Zn ev * e.weight N t Zn j +
            e.weight N t Zn i * e.DNew N (fun s Y => e.weight N s Y j) t Zn ev) *
          (e.primP N (tauLong e.β e.κ N) t (Zn i) (Zn j) -
            e.primP N (mLong e.β e.κ N) t (Zn i) (Zn j))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1231-1254 (B.4.9). Route: translation in `𝓘_l`, integration by parts, `eq:each`,
signed Bernstein with a split at `b`, Lemma `delete`. -/
theorem dot_weight_long : WeightDerivStatement := by
  sorry

end CoulombCutoff
