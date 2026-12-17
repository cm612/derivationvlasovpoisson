module

public import CoulombCutoff.Long.S5Paths.Group

/-!
# rev3 §5.2: the far field (node B.5.2)

Realises L1586-1603.  Split off `G = χ(2|·|/b) K_ε` (equal to `K_ε` up to `b/2`, zero beyond `b`),
`b = L^{-12.5}`.  At a fixed time, under the product law, Bernstein conditional on one label bounds
the error of the remaining field `(1/N)∑_{k≠i}(K_ε - G)(x_i - x_k)` relative to `E_t(x_i)` by
`C(√(𝒫/(Nb)) + 𝒫/(Nb²) + b + N⁻¹) ≲ L^{-11.98}` simultaneously in `i`, outside probability
`e^{-c𝒫}`; the force and its second moment are bounded by `C/b²` and `C/b`, the omitted field by
`C b`.  By comparison of laws, Fubini and Markov the exceptional times have total length
`O(e^{-c'𝒫})` outside probability `O_D(N^{-D})`.

Lean form: four claims for the parameter set `rangeOf β` (`eFar = 11.98` or `11.7`, §5.7):
`far_field_prob` (fixed time, product law `μ_t^{⊗N}`, `μ_t = g_t dz`); `far_field_numerics`;
`far_field_kernel` (the three kernel bounds, deterministic); `far_field_times` (the exceptional
times along the actual flow, up to the stops).
Differs from the paper: `E_t` is `selfField` of `f`; "second moment" is
`sup_x ∫ |K_ε - G|²(x - y) ρ_t(y) dy` with `ρ_t` the spatial density of `g_t`; the total length is
`≤ C' e^{-c'𝒫}` with `c', C'` chosen first; the integrated error on intervals of length `O(H)`
(L1597-1599) is a consequence and not restated.

Main declarations: `farKernelLong`, `far_field_prob`, `far_field_numerics`, `far_field_kernel`,
`far_field_times`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The remaining kernel `K_ε - χ(2|·|/b) K_ε` (rev3 L1586-1589). -/
noncomputable def farKernelLong (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ) (x : Pos) : Pos :=
  Kε x - χ (2 * ‖x‖ / b) • Kε x

/-- The error of the remaining field at label `i`: `|N⁻¹ ∑_{k≠i} (K_ε - G)(x_i - x_k) - E_t(x_i)|`. -/
noncomputable def farError {N : ℕ} (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (Kε : Pos → Pos)
    (b : ℝ) (t : ℝ) (Z : Config N) (i : Fin N) : ℝ :=
  ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, farKernelLong χ Kε b ((Z i).1 - (Z k).1) -
    selfField ω f t (Z i).1‖

/-- **Far field, fixed time** (rev3 L1590-1598; B.5.2). -/
def FarFieldProbStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | ∃ i, C * (Real.sqrt ((rangeOf β).Pcal N / (N * (rangeOf β).bsc N)) +
            (rangeOf β).Pcal N / (N * (rangeOf β).bsc N ^ 2) + (rangeOf β).bsc N +
            (N : ℝ)⁻¹) < farError ω f χ Kε ((rangeOf β).bsc N) t Z i} ≤
        ENNReal.ofReal (Real.exp (-(c₀ * (rangeOf β).Pcal N)))

/-- rev3 L1590-1598 (B.5.2). Route: conditional Bernstein. -/
theorem far_field_prob : FarFieldProbStatement := by
  sorry

/-- `√(𝒫/(Nb)) + 𝒫/(Nb²) + b + N⁻¹ ≤ 4 L^{-eFar}` (rev3 L1595-1596; B.5.2). -/
theorem far_field_numerics (β : ℝ) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt ((rangeOf β).Pcal N / (N * (rangeOf β).bsc N)) +
        (rangeOf β).Pcal N / (N * (rangeOf β).bsc N ^ 2) + (rangeOf β).bsc N + (N : ℝ)⁻¹ ≤
      4 * lScale N ^ (-(rangeOf β).eFar) := by
  sorry

/-- The kernel bounds: `|K_ε - G| ≤ C/b²`, `sup_x ∫ |K_ε - G|²(x-y) ρ_t(y) dy ≤ C/b`, and the
omitted field `sup_x ∫ |G|(x-y) ρ_t(y) dy ≤ C b` (rev3 L1597-1598; B.5.2). -/
def FarFieldKernelStatement : Prop :=
  PairDet fun N _ C e t =>
    (∀ x, ‖farKernelLong e.χ e.Kε ((rangeOf e.β).bsc N) x‖ ≤ C / (rangeOf e.β).bsc N ^ 2) ∧
    (∀ x, ∫ y, ‖farKernelLong e.χ e.Kε ((rangeOf e.β).bsc N) (x - y)‖ ^ 2 *
        spatialDensity e.g t y ≤ C / (rangeOf e.β).bsc N) ∧
    (∀ x, ∫ y, ‖e.Kε (x - y) - farKernelLong e.χ e.Kε ((rangeOf e.β).bsc N) (x - y)‖ *
        spatialDensity e.g t y ≤ C * (rangeOf e.β).bsc N)

/-- rev3 L1597-1598 (B.5.2). -/
theorem far_field_kernel : FarFieldKernelStatement := by
  sorry

/-- **Exceptional times of the far field** (rev3 L1598-1601; B.5.2): up to the stops, outside
probability `O_D(N^{-D})` the set of times at which the far-field error exceeds the bound has
length `≤ C' e^{-c'𝒫}`. -/
def FarFieldTimesStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D → ∃ c' C' C : ℝ, 0 < c' ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).BeforeStop B Cs ts Z₀ ∧
          C' * Real.exp (-(c' * (rangeOf β).Pcal N)) <
            (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i,
              C * lScale N ^ (-(rangeOf β).eFar) <
                farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) i}).toReal} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1598-1601 (B.5.2). Route: comparison of laws (`eq:transfer`), Fubini, Markov. -/
theorem far_field_times : FarFieldTimesStatement := by
  sorry

end CoulombCutoff
