module

public import CoulombCutoff.Long.S4Pair.R

/-!
# rev3 §4.4: a Taylor remainder (`eq:taylor`, `eq:replace`, node B.4.11)

Realises L1274-1311.  With `ℓ = log g_t`, `T_1 = ∑_i (ℓ(z_i) - ℓ(z̃_i) + ψ_t(z̃_i)·d_i)`, `P = P_0 - T_1`
(`PairEnv.T1`, `PairEnv.Pfull`):
(a) `|T_1| ≼ ∑_i B_i² ≤ 1`;
(b) since `D_0 ψ_t = -∇_x ℓ` and `\dot d_i = e_i - ΔF_i` the position derivatives cancel:
`𝓡 + 𝔇_N T_1 = -∑ ψ_t(z̃_i)·ΔF_i + ∑ ((D_vψ_t)(z̃_i) e_i - (D_xψ_t)(z̃_i) d_i)·d_i`;
(c) `∑_i B_i(|e_i| + B_i) ≪ p` (split `Y` at `r = L^{-10}`, `eq:two`, `eq:bj`, Lemma `disjoint`);
(d) `eq:replace`: `|𝓡 + 𝔇_N T_1 + N⁻¹ ∑_{i<j} U^{K_ε}_t(z̃_i, z̃_j)| ≪ p`.

Lean form: (a), (c), (d) are `PairFixedTimeShift`, for every `ev` solving `eq:res`; (b) is the
exact algebraic identity at a point where `T_1` is differentiable, for a reference density
`g_t` that is positive and `C²` (B.2.8), `𝓡 = longRcal` evaluated at the original variables
`origOf`, `ΔF_i = F_i - E_t(x_i)` for the force of `K_ε` on the original variables.
Differs from the paper: (b) is an identity at the differentiability points of `T_1` only; the
subpower in (a) is `L^σ`.

Main declarations: `T1BoundStatement`, `taylor_remainder_bound`, `taylor_identity`, `BiEiStatement`, `ReplaceStatement`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `|T_1| ≼ ∑_i B_i²` (rev3 L1285; B.4.11). -/
def T1BoundStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ CA e sh t Zn =>
    |e.T1 sh t Zn| ≤ CA * lScale N ^ σ * ∑ i, Bi sh t Zn i ^ 2

/-- rev3 L1285 (B.4.11). Route: Taylor's formula for `ℓ`, `eq:score`, `eq:quadrows`. -/
theorem taylor_remainder_bound : T1BoundStatement := by
  sorry

/-- **The identity for `𝓡 + 𝔇_N T_1`** (rev3 L1286-1292; B.4.11). -/
theorem taylor_identity (e : PairEnv) (N : ℕ) (hN : 2 ≤ N) (sh : PairShift N) (hs : sh.Spec e)
    (hsol : IsClassicalVPSolution e.ω e.f) (t : ℝ) (hg : ContDiff ℝ 2 (e.g t))
    (hpos : ∀ z, 0 < e.g t z) (Zn : Config N) (ev : Fin N → Pos)
    (hres : e.ResidualEq N sh t Zn ev)
    (hT : DifferentiableAt ℝ (fun q : ℝ × Config N => e.T1 sh q.1 q.2) (t, Zn)) :
    longRcal e.ω e.f e.g e.Kε t (origOf sh t Zn) +
        e.DNew sh (fun s Y => e.T1 sh s Y) t Zn ev =
      -∑ i, inner ℝ (score e.g t (Zn i))
          (particleForce e.Kε (origOf sh t Zn) i - selfField e.ω e.f t (Zn i).1) +
      ∑ i, inner ℝ
          (fderiv ℝ (fun v : Pos => score e.g t ((Zn i).1, v)) (Zn i).2 (ev i) -
            fderiv ℝ (fun x : Pos => score e.g t (x, (Zn i).2)) (Zn i).1 (dTot sh t Zn i))
          (dTot sh t Zn i) := by
  sorry

/-- `∑_i B_i (|e_i| + B_i) ≪ p` (rev3 L1293-1305; B.4.11). -/
def BiEiStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ CA e sh t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N sh t Zn ev →
      ∑ i, Bi sh t Zn i * (‖ev i‖ + Bi sh t Zn i) ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1293-1305 (B.4.11). Route: split `Y` at `r = L^{-10}`, Bernstein, `eq:two`, `eq:bj`. -/
theorem Bi_ei_small : BiEiStatement := by
  sorry

/-- **`eq:replace`** (rev3 L1306-1311; B.4.11). -/
def ReplaceStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ CA e sh t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N sh t Zn ev →
      |longRcal e.ω e.f e.g e.Kε t (origOf sh t Zn) +
          e.DNew sh (fun s Y => e.T1 sh s Y) t Zn ev +
          (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 `eq:replace` (L1306-1311; B.4.11). Route: `taylor_identity`, `Bi_ei_small`,
Lemma `disjoint` and `eq:canonical`. -/
theorem replace_bound : ReplaceStatement := by
  sorry

end CoulombCutoff
