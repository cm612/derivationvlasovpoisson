module

public import CoulombCutoff.Long.S7Fluct.Repeat
public import CoulombCutoff.Infra.Fluct.Hoeffding
public import CoulombCutoff.Infra.Fluct.Sobolev

/-!
# Fourier pairings in the shear coordinates (rev3 §7)

Realises the Fourier-pairing step of the proof of Theorem 4 (rev3 L2254-2281; node B.7.4, R3.7.4):
with the shear `S_t(x, v) = (x - t v, v)` (`xShear (-t)`, B.I7.1) and the test functions
`φ_{t,ξ}(z) = e^{-i ξ·S_t z}`, put `Z^♯(t, ξ) = ⟨𝒵_N(t), φ_{t,ξ}⟩`, `Y^♯(t, ξ) = ⟨𝒴_N(t), φ_{t,ξ}⟩`.
The printed claims:
* "these are Fourier transforms of finite measures": `b_0^{t,ζ}(z)` is `∫ ζ dm_{t,z}` for a
  finite signed measure of total variation `≲ 1` (`adjoint_signed_kernel`; `𝓛_s` acts by a signed
  kernel after integration by parts, iterated kernels summed by the exponential series);
* `‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t - s| ⟨ξ⟩` (`adjoint_shear_lipschitz`);
* both pairings are bounded by `C√N` and Lipschitz in time with constant
  `C√N (1 + ε^{-2}) ⟨ξ⟩` (`pairing_bounds_sqrtN`);
* for `|ξ| ≤ 2N^a`, `a > 1`: `E sup_t |Z^♯ - Y^♯|² ≲_a p² ⟨ξ⟩⁴/N` and `E sup_t |Y^♯|² ≲_a log N`
  (`pairing_sup_bounds`; by a mesh of step `N^{-4-a}`, `Zn_sub_Yn_bound` for the real and imaginary
  parts divided by `C_T ⟨ξ⟩²`, and Hoeffding's inequality, `hoeffding_sum`, B.I7.6).

Lean form: `Z^♯`, `Y^♯` are complex-valued (`zSharp`, `ySharp`), `e^{-i θ} = cos θ - i sin θ`, via the
real test functions `shearCos`, `shearSin` (`C²_b` with norm `≲ ⟨ξ⟩²`); `⟨ξ⟩ = √(1 + |ξ|²)`
(`phaseBr`); the sup over `t` of the lower integral is `⨆ t ∈ [0,T]` in `ℝ≥0∞`; the expectation
is the `initialLaw`-lower integral.

Differs from the paper: the measure representation is for the real-valued adjoint family on
`C²_b` data (as a pair of finite positive measures, whose total mass dominates the total
variation); constants `C` depend on `a` (not on `ξ, N`) and on `ω, T, β, c, κ, C₀`, the datum.

Main declarations: `shearCos`, `shearSin`, `phaseBr`, `zSharp`, `ySharp`, `adjoint_signed_kernel`,
`adjoint_shear_lipschitz`, `pairing_bounds_sqrtN`, `pairing_sup_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `⟨ξ⟩ = (1 + |ξ|²)^{1/2}` on phase space (B.7.4). -/
noncomputable def phaseBr (ξ : Phase) : ℝ := Real.sqrt (1 + phaseNormSq ξ)

/-- `z ↦ cos(ξ · S_t z)`, `S_t(x,v) = (x - t v, v)` (rev3 L2254-2256; B.7.4). -/
noncomputable def shearCos (t : ℝ) (ξ : Phase) (z : Phase) : ℝ := cosTest ξ (xShear (-t) z)

/-- `z ↦ sin(ξ · S_t z)` (B.7.4). -/
noncomputable def shearSin (t : ℝ) (ξ : Phase) (z : Phase) : ℝ := sinTest ξ (xShear (-t) z)

/-- `Z^♯(t, ξ) = ⟨𝒵_N(t), φ_{t,ξ}⟩`, `φ_{t,ξ}(z) = e^{-iξ·S_t z} = cos - i sin`, for the
configuration `Z = Z(t)` (rev3 L2256-2257; B.7.4). -/
noncomputable def zSharp (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N) (ξ : Phase) : ℂ :=
  (fluctPairing f (shearCos t ξ) t Z : ℂ) - Complex.I * (fluctPairing f (shearSin t ξ) t Z : ℂ)

/-- `Y^♯(t, ξ) = ⟨𝒴_N(t), φ_{t,ξ}⟩ = ⟨𝒵_N(0), b_0^{t,φ_{t,ξ}}⟩` for the initial configuration `Z₀`
(rev3 L2256-2257; B.7.4). -/
noncomputable def ySharp (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ)
    {N : ℕ} (Z₀ : Config N) (ξ : Phase) : ℂ :=
  (linFluctPairing f b t (shearCos t ξ) Z₀ : ℂ) -
    Complex.I * (linFluctPairing f b t (shearSin t ξ) Z₀ : ℂ)

/-- **`Y^♯` is the Fourier transform of a finite measure** (rev3 L2258-2263, R3.7.4; B.7.4):
`b_0^{t,ζ}(z) = ∫ ζ dμ⁺_{t,z} - ∫ ζ dμ⁻_{t,z}` for all `ζ ∈ C²_b`, with finite positive measures of
total mass `≤ C` (so the total variation is `≤ C`), uniformly in `t ∈ [0,T]`, `z`. -/
theorem adjoint_signed_kernel :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C : ℝ, 0 < C ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ∃ μp μn : Measure Phase, IsFiniteMeasure μp ∧
        IsFiniteMeasure μn ∧ μp Set.univ + μn Set.univ ≤ ENNReal.ofReal C ∧
        ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
          b t ζ 0 z = ∫ w, ζ w ∂μp - ∫ w, ζ w ∂μn := by
  sorry

/-- **Lipschitz dependence on the time of the shear test** (rev3 L2265-2268, R3.7.4; B.7.4):
`‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t - s| ⟨ξ⟩`, for the cosine and the sine tests. -/
theorem adjoint_shear_lipschitz :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C : ℝ, 0 < C ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ ξ z : Phase,
        |b t (shearCos t ξ) 0 z - b s (shearCos s ξ) 0 z| ≤ C * |t - s| * phaseBr ξ ∧
        |b t (shearSin t ξ) 0 z - b s (shearSin s ξ) 0 z| ≤ C * |t - s| * phaseBr ξ := by
  sorry

/-- **Size and Lipschitz continuity of the pairings** (rev3 L2268-2270, R3.7.4; B.7.4): `|Z^♯|,
|Y^♯| ≤ C √N`, and both are Lipschitz in `t ∈ [0,T]` with constant `C √N (1 + ε^{-2}) ⟨ξ⟩`. -/
theorem pairing_bounds_sqrtN :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ξ : Phase,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖zSharp f t (Φ t Z₀) ξ‖ ≤ C * Real.sqrt N ∧ ‖ySharp f b t Z₀ ξ‖ ≤ C * Real.sqrt N) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖zSharp f t (Φ t Z₀) ξ - zSharp f s (Φ s Z₀) ξ‖ ≤
          C * Real.sqrt N * (1 + (cutoffScale β N)⁻¹ ^ 2) * phaseBr ξ * |t - s| ∧
        ‖ySharp f b t Z₀ ξ - ySharp f b s Z₀ ξ‖ ≤
          C * Real.sqrt N * (1 + (cutoffScale β N)⁻¹ ^ 2) * phaseBr ξ * |t - s|) := by
  sorry

/-- **Expected suprema of the pairings** (rev3 L2271-2281, R3.7.4; B.7.4): for `a > 1` there is `C`
with, for `|ξ| ≤ 2 N^a`, `E sup_{t ≤ T} |Z^♯ - Y^♯|² ≤ C p² ⟨ξ⟩⁴/N` and
`E sup_{t ≤ T} |Y^♯|² ≤ C log N`. -/
theorem pairing_sup_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ a : ℝ, 1 < a → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ ξ : Phase, Real.sqrt (phaseNormSq ξ) ≤ 2 * (N : ℝ) ^ a →
      (∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (‖zSharp f t (Φ t Z₀) ξ - ySharp f b t Z₀ ξ‖ ^ 2) ∂(initialLaw fin N) ≤
        ENNReal.ofReal (C * pLong β κ N ^ 2 * phaseBr ξ ^ 4 / N)) ∧
      (∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (‖ySharp f b t Z₀ ξ‖ ^ 2) ∂(initialLaw fin N) ≤
        ENNReal.ofReal (C * Real.log N)) := by
  sorry

end CoulombCutoff
