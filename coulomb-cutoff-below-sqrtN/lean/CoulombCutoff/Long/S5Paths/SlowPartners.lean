module

public import CoulombCutoff.Long.S5Paths.LowMid

/-!
# rev3 §5.4: slow encounters of a possible partner (node B.5.9)

Realises L1752-1804.  To prove `eq:partner` bound the absolute impulse of `G/N` received by `j`
during `J`.  First exclude possible partners `j` having a very slow encounter, i.e. some `k ≠ j` with
`d(z_j, z_k) ≤ C S`, `min_J |x_s(z_j) - x_s(z_k)| ≤ C H η`, `S = η L^{θ+δ}`: condition on `z_i`
and apply Lemma `forest` (B.2.5); by `eq:pathtube` the probability of `eq:possible` and the
conditional probability of a very slow encounter are `A = C H³ U min(U³,1) η²`,
`π = C H³ S⁴ η²`; `Nπ ≲ L^{-7}` and `N²Aπ/ℳ = o(1)` (numerology, B.5.12): at most `ℳ` possible
partners are lost.  Set `V = H⁻¹ L^{-(14.19+θ)/3}`.  For the remaining `j` the impulse at speeds below
`V` is bounded by the row sum of the symmetric kernel
`B(z,z') = N⁻¹ ∫_J 1_{Hη ≤ b, |Y_s| ≤ Cb}/(Hη + |Y_s|)² ds + η² 1_{d(z,z') ≤ CV, min_J|Y_s| ≤ CHη}/max(S, d(z,z'))`,
`Y_s = x_s(z) - x_s(z')`, with `N sup_z ∫ B dμ ≲ Hb + N H³ η⁴ V³`, `‖B‖_∞ ≲ (N H η²)⁻¹ + η²/S`,
both `O(L^{-δ} ξ)`; Lemma `delete` (threshold `L^{δ/4}`, B.2.7) gives impulse below `V` of `o(ξ)`
outside `O(ℳ)` labels.

Lean form: `slow_partners_excluded` (probabilistic, `PathProb`), `slowKernel` with
`slow_kernel_bounds` (deterministic, `PathDet`, for the reference law at the start `a`), and
`impulse_below_V` (probabilistic: outside `O(ℳ)` labels the impulse of `G/N` received by `j` at
relative speeds `< V` during `J` is `≤ C_c L^{-δ/4} ξ`, `o(ξ)` read as an explicit power gain).
Differs from the paper: `o(ξ)` is `≤ C_c L^{-δ/4} ξ`; the indicator `1_{Hη ≤ b}` is printed inside
the time integral and kept there; `C` of the kernel is the comparison constant `C_c`; `T`, `a ≤ ts`
are made explicit (the start is reached before the stop).

Main declarations: `slowKernel`, `slow_partners_excluded`, `slow_kernel_bounds`, `impulse_below_V`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The symmetric kernel `B(z, z')` of rev3 L1773-1780 (B.5.9), with comparison constant `Cc`,
speed cut `V`, scale `S`, interval `[0, LJ]` from the start `a`:
`N⁻¹ (∫_0^{L_J} 1_{Hη ≤ b, |Y_s| ≤ C b}/(Hη + |Y_s|)² ds) + η² 1_{…}/max(S, d(z,z'))`
(the time integral covers only the first term). -/
noncomputable def slowKernel (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (a LJ H V S b Cc : ℝ)
    (z z' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * (∫ s in (0 : ℝ)..LJ,
      (if H * etaScale β N ≤ b ∧ ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * b then
        (H * etaScale β N + ‖refPos φ a s z - refPos φ a s z'‖) ^ (-(2 : ℝ)) else 0)) +
    etaScale β N ^ 2 *
      (if phaseDist z z' ≤ Cc * V ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos φ a s z - refPos φ a s z'‖ ≤ Cc * H * etaScale β N then
        1 / max S (phaseDist z z') else 0)

/-- **Very slow partners** (rev3 L1752-1771; B.5.9): at most `C_c ℳ` possible partners have a very
slow encounter. -/
def SlowPartnersStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      Cc * (rangeOf pd.β).Mcal N H U <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j => ∃ k, k ≠ j ∧
          phaseDist (pd.Φ a Z₀ j) (pd.Φ a Z₀ k) ≤ Cc * (rangeOf pd.β).Sslow pd.β N H U ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)‖ ≤
              Cc * H * etaScale pd.β N)).card : ℝ)

/-- rev3 L1752-1771 (B.5.9). Route: `eq:pathtube`, Lemma `forest` (B.2.5). -/
theorem slow_partners_excluded : SlowPartnersStatement := by
  sorry

/-- **The kernel `B`** (rev3 L1773-1790; B.5.9): `N sup_z ∫ B dμ ≲ H b + N H³ η⁴ V³` and
`‖B‖_∞ ≲ (N H η²)⁻¹ + η²/S`, `μ = g_a dz` the reference law at the start. -/
def SlowKernelBoundsStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    (∀ z : Phase, (N : ℝ) * ∫ z', slowKernel e.φ e.β N a LJ H (r.Vcut N H U) (r.Sslow e.β N H U)
        (r.bsc N) Cc z z' ∂(vlasovMeasure e.g a) ≤
      C * (H * r.bsc N + N * H ^ 3 * etaScale e.β N ^ 4 * r.Vcut N H U ^ 3)) ∧
    (∀ z z' : Phase, |slowKernel e.φ e.β N a LJ H (r.Vcut N H U) (r.Sslow e.β N H U)
        (r.bsc N) Cc z z'| ≤
      C * (((N : ℝ) * H * etaScale e.β N ^ 2)⁻¹ + etaScale e.β N ^ 2 / r.Sslow e.β N H U))

/-- rev3 L1782-1790 (B.5.9). Route: spatial integration and `eq:pathtube` on dyadic phase
distances. -/
theorem slow_kernel_bounds : SlowKernelBoundsStatement := by
  sorry

/-- **Impulse below speed `V`** (rev3 L1790-1798; B.5.9): outside `O(ℳ)` possible partners, the
absolute impulse of `G/N` (`G = χ(2|·|/b) K_ε`) received by `j` during `J` (up to the stop) from
third particles at relative speed `< V` is at most `C_c L^{-δ/4} ξ`. -/
def ImpulseBelowVStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      Cc * (rangeOf pd.β).Mcal N H U <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
          Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf pd.β).xi pd.β N H U <
            ∑ k ∈ Finset.univ.erase j,
              ∫ s in a..(min (a + LJ) ts),
                if ‖(pd.Φ s Z₀ j).2 - (pd.Φ s Z₀ k).2‖ < (rangeOf pd.β).Vcut N H U then
                  (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1) -
                    farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N)
                      ((pd.Φ s Z₀ j).1 - (pd.Φ s Z₀ k).1)‖ else 0)).card : ℝ)

/-- rev3 L1790-1798 (B.5.9). Route: row sums of `slowKernel`, Lemma `delete` (B.2.7). -/
theorem impulse_below_V : ImpulseBelowVStatement := by
  sorry

end CoulombCutoff
