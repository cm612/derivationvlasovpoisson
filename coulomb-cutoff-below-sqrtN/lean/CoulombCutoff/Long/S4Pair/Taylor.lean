module

public import CoulombCutoff.Long.S4Pair.R

/-!
# rev3 §4.4: a Taylor remainder (`eq:taylor`, `eq:replace`, node B.4.11)

Realises L1274-1311.  "Write `d_i = ṽ_i - v_i` also where the auxiliary cutoff in `eq:inverse`
acts." With `ℓ = log g_t`, `T_1 = ∑_i (ℓ(z_i) - ℓ(z̃_i) + ψ_t(z̃_i)·d_i)`, `P = P_0 - T_1`
(`PairEnv.T1of`, `PairEnv.T1`, `PairEnv.Pfull`):
(a) `|T_1| ≼ ∑_i B_i² ≤ 1`;
(b) since `D_0 ψ_t = -∇_x ℓ` and `\dot d_i = e_i - ΔF_i` the position derivatives cancel:
`𝓡 + 𝔇_N T_1 = -∑ ψ_t(z̃_i)·ΔF_i + ∑ ((D_vψ_t)(z̃_i) e_i - (D_xψ_t)(z̃_i) d_i)·d_i`;
(c) `∑_i B_i(|e_i| + B_i) ≪ p` (split `Y` at `r = L^{-10}`, `eq:two`, `eq:bj`, Lemma `disjoint`);
(d) `eq:replace`: `|𝓡 + 𝔇_N T_1 + N⁻¹ ∑_{i<j} U^{K_ε}_t(z̃_i, z̃_j)| ≪ p`.

Lean form:
* (a), (c), (d) are `PairFixedTimeShift` (new variables `Z̃`, `d_i = velocityShift(Z̃)`, original
  variables `S(Z̃)`, `B_i = bRow` with constant `Cb`), for every `ev` solving `eq:res`; in (d) the
  quantity `𝓡 + 𝔇_N T_1` is the right-hand side `taylorRHS` of (b) (which is what the paper
  estimates), with `d = velocityShift(Z̃)` and `e = ev`.
* (b) `taylor_identity` is the identity along a path, with the paper's hypotheses (G18): `g` is
  transported by the characteristics (`g_s(φ_{s,t} z) = g_t(z)`, which gives `D_0 ℓ = 0` and, with
  the variation equation, `D_0 ψ_t = -∇_x ℓ`), positive and jointly `C¹`, and `ψ` is jointly
  differentiable in `(t, z)` at the points `z̃_i(t)` (the paper: "all derivatives can be taken
  almost everywhere", L1509; `ψ` is locally Lipschitz by `eq:score`); `Z(s) = Φ_s Z₀` is a
  trajectory of the particle flow; `Z̃(s)` is any path of new variables with the same positions
  near `t` (the change of variables only changes velocities), differentiable at `t`
  ("`d` differentiable"); `d_i = ṽ_i - v_i` and
  `e_i = \dot ṽ_i - E_t(x_i)` (`eVelPath`). Then `s ↦ T_1(s, Z(s), Z̃(s))` has derivative
  `taylorRHS - 𝓡` at `t`. No hypothesis on the auxiliary cutoff is needed, because `d_i` is
  `ṽ_i - v_i` and not `∑_k d_{ik}` (L1279-1280); where the cutoff is one, `d_i = velocityShift(Z̃)`
  and `e` solves `eq:res` (B.4.1), which is how (b) and (d) combine.
Differs from the paper: (b) is stated as a derivative along trajectories (`HasDerivAt`), not
through the generator; the subpower in (a) is `L^σ`.

Main declarations: `T1BoundStatement`, `taylor_remainder_bound`, `taylor_identity`,
`BiEiStatement`, `ReplaceStatement`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `|T_1| ≼ ∑_i B_i²` (rev3 L1285; B.4.11). -/
def T1BoundStatement : Prop :=
  PairFixedTimeShift fun N σ _ Cb _ _ CA e t Zn =>
    |e.T1 N t Zn| ≤ CA * lScale N ^ σ * ∑ i, e.Bi Cb N t Zn i ^ 2

/-- rev3 L1285 (B.4.11). Route: Taylor's formula for `ℓ`, `eq:score`, `shift_domination`,
`eq:quadrows`. -/
theorem taylor_remainder_bound : T1BoundStatement := by
  sorry

/-- **The identity for `𝓡 + 𝔇_N T_1`** (rev3 L1286-1292; B.4.11), along a trajectory; see the
module docstring. -/
theorem taylor_identity (e : PairEnv) (N : ℕ) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z)
    (Φ : ℝ → Config N → Config N) (hΦ : IsParticleFlow e.Kε Φ) (Z₀ : Config N)
    (Zt : ℝ → Config N) (t : ℝ) (hx : ∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1)
    (hZt : DifferentiableAt ℝ Zt t)
    (hψ : ∀ i, DifferentiableAt ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, Zt t i)) :
    HasDerivAt (fun s => e.T1of s (Φ s Z₀) (Zt s))
      (e.taylorRHS t (Zt t) (fun i => (Zt t i).2 - (Φ t Z₀ i).2) (fun i => e.eVelPath Zt t i) -
        longRcal e.ω e.f e.g e.Kε t (Φ t Z₀)) t := by
  sorry

/-- `∑_i B_i (|e_i| + B_i) ≪ p` (rev3 L1293-1305; B.4.11). -/
def BiEiStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∑ i, e.Bi Cb N t Zn i * (‖ev i‖ + e.Bi Cb N t Zn i) ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1293-1305 (B.4.11). Route: split `Y` at `r = L^{-10}`, Bernstein, `eq:two`, `eq:bj`. -/
theorem Bi_ei_small : BiEiStatement := by
  sorry

/-- **`eq:replace`** (rev3 L1306-1311; B.4.11): `𝓡 + 𝔇_N T_1`, i.e. the right-hand side of
`taylor_identity` with `d = velocityShift(Z̃)` and `e` solving `eq:res`, is `-N⁻¹ ∑_{i<j} U^{K_ε}_t`
up to `≪ p`. -/
def ReplaceStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      |e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 `eq:replace` (L1306-1311; B.4.11). Route: `Bi_ei_small`, `shift_domination`,
Lemma `disjoint` and `eq:canonical`. -/
theorem replace_bound : ReplaceStatement := by
  sorry

end CoulombCutoff
