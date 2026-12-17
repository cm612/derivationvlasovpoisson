module

public import CoulombCutoff.Long.S4Pair.Defs

/-!
# rev3 §4.1: the residual identity `eq:res` (node B.4.1)

Realises `eq:res` (rev3 L1093-1101): along the shifted dynamics `e_i = ∑_{k≠i} C_{ik} + R^*_i`,
`R^* = D_v d e - D_x d d`, with `e_i = \dot{ṽ}_i - E_t(x_i)`, `C = Y + A`.

Lean form: `Z̃(t) = tilde(t, Φ_t Z₀)` along a particle flow `Φ` of `K_ε`; the conclusion is
`ResidualEq` at `(t, Z̃(t))` for `ev i = eVelPath`.  The paper's derivation differentiates
`eq:inverse` using `D_0 d_{ik} = -K^m/N + A_{ik}` (`PairShift.Spec.transport`).
Differs from the paper: smoothness of `d` is the explicit hypothesis `hd` (the paper says "all
derivatives can be taken almost everywhere", L1509; at points of differentiability only), and
`cut ≡ 1` near `t` (the identity is the one on the good image, where the cutoff of `eq:inverse` is
one, L1012-1013).  `N ≥ 2` for `E_t(x_i)/(N-1)`.

Main declarations: `ResStatement`, `ei_decomposition`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **`eq:res`** (rev3 L1093-1101; B.4.1); see the module docstring. -/
def ResStatement : Prop :=
  ∀ (e : PairEnv) (N : ℕ), 2 ≤ N → IsClassicalVPSolution e.ω e.f →
  IsVlasovCharacteristic e.ω e.f e.φ → ∀ sh : PairShift N, sh.Spec e →
  ∀ Φ : ℝ → Config N → Config N, IsParticleFlow e.Kε Φ → ∀ Z₀ : Config N, ∀ t : ℝ,
    (∀ i k, DifferentiableAt ℝ (fun p : ℝ × Phase × Phase => sh.d p.1 p.2.1 p.2.2)
      (t, (sh.tilde t (Φ t Z₀) i), (sh.tilde t (Φ t Z₀) k))) →
    DifferentiableAt ℝ (fun s => sh.tilde s (Φ s Z₀)) t →
    (∀ᶠ s in nhds t, sh.cut s (sh.tilde s (Φ s Z₀)) = 1) →
      e.ResidualEq N sh t (sh.tilde t (Φ t Z₀))
        (fun i => e.eVelPath (fun s => sh.tilde s (Φ s Z₀)) t i)

/-- rev3 `eq:res` (L1093-1101; B.4.1). Route: differentiate `eq:inverse`. -/
theorem ei_decomposition : ResStatement := by
  sorry

end CoulombCutoff
