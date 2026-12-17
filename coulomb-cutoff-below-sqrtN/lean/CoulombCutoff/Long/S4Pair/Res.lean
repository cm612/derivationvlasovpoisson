module

public import CoulombCutoff.Long.S4Pair.Defs

/-!
# rev3 §4.1: the residual identity `eq:res` (node B.4.1)

Realises `eq:res` (rev3 L1093-1101): along the shifted dynamics `e_i = ∑_{k≠i} C_{ik} + R^*_i`,
`R^* = D_v d e - D_x d d`, with `e_i = \dot{ṽ}_i - E_t(x_i)`, `C = Y + A`; "Translating the
integral in `eq:d` gives `D_0 d_{ik} = -K^m(x_i - x_k)/N + A_{ik}`. Since `ẋ_i = ṽ_i - d_i`,
differentiating `eq:inverse` yields `eq:res`".

Lean form: a path statement with the §3 objects (`d_{ik} = dPair`, `A_{ik} = aPair`,
`d_i = velocityShift`). `Z(s) = Φ_s Z₀` is a trajectory of the particle flow of `K_ε`; `Z̃(s)` is
a path of new variables that solves `eq:inverse` with cutoff one, `x̃_i = x_i`,
`ṽ_i = v_i + d_i(Z̃)`, for `s` near `t` (this is `Z̃(s) = tl(s, Z(s))` for the map of §3 where the
auxiliary cutoff of `eq:inverse` is one near `t`, L1012-1013). The conclusion is `ResidualEq` at
`(t, Z̃(t))` for `e_i = eVelPath`. The transport identity is the §3 claim `dPair_transport` (B.3.3).
Differs from the paper: differentiability of `d_{ik}` at the points of the path and of `Z̃` at `t`
are explicit hypotheses (the paper: "all derivatives can be taken almost everywhere", L1509);
`N ≥ 2` for `E_t(x_i)/(N-1)`.

Main declarations: `ResStatement`, `ei_decomposition`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:res`** (rev3 L1093-1101; B.4.1); see the module docstring. -/
def ResStatement : Prop :=
  ∀ (e : PairEnv) (N : ℕ), 2 ≤ N → IsClassicalVPSolution e.ω e.f →
  IsVlasovCharacteristic e.ω e.f e.φ → IsCutoffProfile e.χ → ∀ C₀ : ℝ,
  IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε →
  ∀ Φ : ℝ → Config N → Config N, IsParticleFlow e.Kε Φ → ∀ Z₀ : Config N,
  ∀ Zt : ℝ → Config N, ∀ t : ℝ,
    (∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1 ∧
      (Zt s i).2 = (Φ s Z₀ i).2 + e.dRow N s (Zt s) i) →
    DifferentiableAt ℝ Zt t →
    (∀ i k, i ≠ k → DifferentiableAt ℝ (fun p : ℝ × Phase × Phase => e.dik N p.1 p.2.1 p.2.2)
      (t, Zt t i, Zt t k)) →
      e.ResidualEq N t (Zt t) (fun i => e.eVelPath Zt t i)

/-- rev3 `eq:res` (L1093-1101; B.4.1). Route: differentiate `eq:inverse` along the path, the
chain rule, and `dPair_transport` (B.3.3). -/
theorem ei_decomposition : ResStatement := by
  sorry

end CoulombCutoff
