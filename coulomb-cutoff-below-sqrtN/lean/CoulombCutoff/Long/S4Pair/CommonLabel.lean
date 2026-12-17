module

public import CoulombCutoff.Long.S4Pair.Taylor

/-!
# rev3 §4.5: terms with a common label (node B.4.12)

Realises L1313-1362.  Along the shifted paths the derivative of `P^l_{ij}` is
`-U_{ij}/N + B^l_{ij} + g^l_{ij}·e_i + g^l_{ji}·e_j - h^l_{ij}·d_i - h^l_{ji}·d_j`
(`pair_derivative`; the leading term is independent of `l`).  Restricting the long position sum
`∑ w_i w_j h^τ_{ij}·d_i` and the long velocity sum `∑ w_i w_j g^τ_{ij}·e_i` (with `e_i` from
`eq:res`) first in `i, j`, then in `k`, to `𝒢`, and discarding the terms with a common label
(`j = k`, one-body), costs `≪ p` (`position_common_label`, `velocity_common_label`): what is left
are the two signed sums over distinct indices of `𝒢` (`tripleSum`).  (= rev4 A.S4.17.)

Lean form: `PairFixedTimeShift`, for every `ev` solving `eq:res` and every maximal row-good `𝒢`;
`d_i = dTot`, `e_i = ev i`, `C_{ik}` as in `Defs`.  `pair_derivative` is an identity at a point of
differentiability of `P^l_{ij}`, `i ≠ j`.
Differs from the paper: the two claims are stated as the displayed reductions (printed in
prose: "restrict ... to 𝒢 ... we are left with two signed sums on distinct indices"); the sums over
`i ≠ j` are ordered.

Main declarations: `pair_derivative`, `PositionCommonStatement`, `VelocityCommonStatement`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The derivative of `P^l_{ij}` along the shifted dynamics (rev3 L1313-1318; B.4.12). -/
theorem pair_derivative (e : PairEnv) (N : ℕ) (hN : 2 ≤ N) (sh : PairShift N) (hs : sh.Spec e)
    (hsol : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (l t : ℝ) (Zn : Config N) (ev : Fin N → Pos) (i j : Fin N) (hij : i ≠ j)
    (hd : DifferentiableAt ℝ (fun q : ℝ × Config N => e.primP N l q.1 (q.2 i) (q.2 j)) (t, Zn)) :
    e.DNew sh (fun s Y => e.primP N l s (Y i) (Y j)) t Zn ev =
      -(e.ctx.Ukernel (e.Ktau N) t (Zn i) (Zn j)) / N + e.primB N l t (Zn i) (Zn j) +
        inner ℝ (e.gP N l t (Zn i) (Zn j)) (ev i) + inner ℝ (e.gP N l t (Zn j) (Zn i)) (ev j) -
        inner ℝ (e.hP N l t (Zn i) (Zn j)) (dTot sh t Zn i) -
        inner ℝ (e.hP N l t (Zn j) (Zn i)) (dTot sh t Zn j) := by
  sorry

/-- Position terms: `∑_{i≠j} w_i w_j h^τ_{ij}·d_i` is, up to `≪ p`, the signed sum
`∑_{i,j,k ∈ 𝒢 distinct} h^τ_{ij}·d_{ik}` (rev3 L1319-1333, L1352-1358; B.4.12). -/
def PositionCommonStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ CA e sh t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N sh t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (dTot sh t Zn i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (sh.d t (Zn i) (Zn k)))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1319-1333, L1352-1358 (B.4.12). Route: `eq:active`, `eq:bj`, `eq:two`, Lemma `disjoint`. -/
theorem position_common_label : PositionCommonStatement := by
  sorry

/-- Velocity terms: `∑_{i≠j} w_i w_j g^τ_{ij}·e_i` is, up to `≪ p`, the signed sum
`∑_{i,j,k ∈ 𝒢 distinct} g^τ_{ij}·C_{ik}` (rev3 L1334-1362; B.4.12). -/
def VelocityCommonStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ CA e sh t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N sh t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.Cik N sh t Zn i k))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1334-1362 (B.4.12). Route: substitute `eq:res`, `eq:active`, `eq:bj`, `eq:two`. -/
theorem common_label_long : VelocityCommonStatement := by
  sorry

end CoulombCutoff
