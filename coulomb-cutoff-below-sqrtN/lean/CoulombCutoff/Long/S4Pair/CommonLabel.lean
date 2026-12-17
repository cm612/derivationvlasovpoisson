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
`d_{ik} = dPair`, `d_i = velocityShift` (§3 objects at the new variables), `e_i = ev i`, `C_{ik}`
as in `Defs`.  `pair_derivative` is an identity at a point of differentiability of `P^l_{ij}`,
`i ≠ j`, `l > 0`, assuming the continuity in time of `U` along the characteristics (G23).
Differs from the paper: the two claims are stated as the displayed reductions (printed in
prose: "restrict ... to 𝒢 ... we are left with two signed sums on distinct indices"); the sums over
`i ≠ j` are ordered.

Main declarations: `pair_derivative`, `PositionCommonStatement`, `VelocityCommonStatement`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The derivative of `P^l_{ij}` along the shifted dynamics (rev3 L1313-1318; B.4.12), at a point
where `P^l` is jointly differentiable, `l > 0`, with the hypothesis that makes `D_0 P^l = -U_t/N + B^l`
("translating the integral gives", L1119-1120) valid: `u ↦ U_u(φ_{u,t} z̃_i, φ_{u,t} z̃_j)` is
continuous on a neighbourhood of `[t, t + l]` (G23; the Leibniz rule for
`N⁻¹ ∫_t^{t+l} (1 - (u - t)/l) U_u du` needs no more; the density bounds hold only on `[-1, T+1]`). The kernel `K_ε` is odd (`eq:core`), so `U = U^{K^τ}` and `P^l` are symmetric and
the derivative in the second variable is `g^l_{ji}, h^l_{ji}`. -/
theorem pair_derivative (e : PairEnv) (N : ℕ) (hN : 2 ≤ N) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) {C₀ : ℝ}
    (hK : IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε) (l : ℝ) (hl : 0 < l) (t : ℝ)
    (Zn : Config N) (ev : Fin N → Pos) (i j : Fin N) (hij : i ≠ j)
    (hd : DifferentiableAt ℝ (fun q : ℝ × Config N => e.primP N l q.1 (q.2 i) (q.2 j)) (t, Zn))
    (hU : ∃ δ > 0, ContinuousOn
      (fun u => e.ctx.Ukernel (e.Ktau N) u (e.φ u t (Zn i)) (e.φ u t (Zn j)))
      (Set.Ioo (t - δ) (t + l + δ))) :
    e.DNew N (fun s Y => e.primP N l s (Y i) (Y j)) t Zn ev =
      -(e.ctx.Ukernel (e.Ktau N) t (Zn i) (Zn j)) / N + e.primB N l t (Zn i) (Zn j) +
        inner ℝ (e.gP N l t (Zn i) (Zn j)) (ev i) + inner ℝ (e.gP N l t (Zn j) (Zn i)) (ev j) -
        inner ℝ (e.hP N l t (Zn i) (Zn j)) (e.dRow N t Zn i) -
        inner ℝ (e.hP N l t (Zn j) (Zn i)) (e.dRow N t Zn j) := by
  sorry

/-- Position terms: `∑_{i≠j} w_i w_j h^τ_{ij}·d_i` is, up to `≪ p`, the signed sum
`∑_{i,j,k ∈ 𝒢 distinct} h^τ_{ij}·d_{ik}` (rev3 L1319-1333, L1352-1358; B.4.12). -/
def PositionCommonStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.dik N t (Zn i) (Zn k)))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1319-1333, L1352-1358 (B.4.12). Route: `eq:active`, `eq:bj`, `eq:two`, Lemma `disjoint`. -/
theorem position_common_label : PositionCommonStatement := by
  sorry

/-- Velocity terms: `∑_{i≠j} w_i w_j g^τ_{ij}·e_i` is, up to `≪ p`, the signed sum
`∑_{i,j,k ∈ 𝒢 distinct} g^τ_{ij}·C_{ik}` (rev3 L1334-1362; B.4.12). -/
def VelocityCommonStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      |∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
            inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) -
        tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
            (e.Cik N t Zn i k))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1334-1362 (B.4.12). Route: substitute `eq:res`, `eq:active`, `eq:bj`, `eq:two`. -/
theorem common_label_long : VelocityCommonStatement := by
  sorry

end CoulombCutoff
