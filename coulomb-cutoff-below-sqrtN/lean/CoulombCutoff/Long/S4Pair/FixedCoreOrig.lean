module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs
public import CoulombCutoff.Long.S3Shift.Transfer
public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S3Shift.Quadrows
public import CoulombCutoff.Long.S3Shift.Det
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow

/-!
# The fixed-time clause of Proposition 5: the good set in the original variables (B.2.1)

Step (a) of the proof of `eq:fixed` (rev3 L962-1071, L1073-1087; node B.2.1): outside a set of
`μ_t^{⊗N}`-measure `≤ e^{-Ap}` (`eq:rowsB`, `eq:quadrows`, the enlarged `H⁺` rows of B.3.9), a
configuration `Z` of the original variables satisfying `eq:occ` is good for §3 (`ShiftGood` and
`H⁺` rows); at such `Z`, for every `IsShiftMap` `tl`, the new variables `Z̃ = tl t Z` lie in
`ShiftImage`, `S(Z̃) = Z`, `eq:occ` holds at `Z̃` with constants `(C₁, K C₂)`, and the cutoff of
`eq:inverse` is one near `t` along every particle trajectory through `Z` (`CutoffNear`).

* `fixedCore_continuousAt_bPlusRow`: `s ↦ B⁺_i(s, Ψ_{s-t} Z)` is continuous at `t` (risk M);
* `fixedCore_origGood`: the statement above.

Differs from the paper: the paper's "the auxiliary cutoff is one on the good set" is used along
the trajectory near `t` (`CutoffNear`, needed for `eq:res`), via the continuity of `B⁺` and
`velocityChange_exists` (ii) with constant `2 C_σ` and the trivial occupation constant
`C₂ = N/log 2`.

Main declarations: `fixedCore_continuousAt_bPlusRow`, `fixedCore_origGood`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- **`B⁺` is continuous along the particle flow** (rev3 L1006-1008; B.2.1 (a)): for the data of
§4, `s ↦ B⁺_i(s, Ψ_{s-t} Z)` is continuous at `t`.  Informal proof: `B⁺_{ik}(s, z, z') =
(C/N) ∫_0^m χ(|R_{-u}|/(4m)) (ε² + |R_{-u}|²)⁻¹ du` with `R_{-u} = x(φ_{s-u,s} z) - x(φ_{s-u,s} z')`;
the integrand is jointly continuous in `(u, s, z, z')` (`IsVlasovCharacteristic.continuous`,
`χ ∈ C²`, `ε > 0`), so the parametric interval integral is continuous
(`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous`); `s ↦ Ψ_{s-t} Z` is
continuous (`IsParticleFlow.long_facts`).  Risk M. -/
theorem fixedCore_continuousAt_bPlusRow {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (Cb : ℝ) {Ψ : ℝ → Config N → Config N}
    (hΨ : IsParticleFlow Kε Ψ) (t : ℝ) (Z : Config N) (i : Fin N) :
    ContinuousAt (fun s => (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
      (cutoffScale β N) (mLong β κ N) s (Ψ (s - t) Z) i) t := by
  sorry

/-- **The good set in the original variables** (rev3 L962-1071; B.2.1 (a)); see the module
docstring.  Informal proof: `G` is `ShiftGood` (constants `C_σ ≥ 1` of `eq:rowsB`, exponent
`2c₀ = min` of the exponents of `eq:rowsB`, `eq:quadrows`, B.3.9) together with the `H⁺` rows;
its complement in `eq:occ` is covered by the three exceptional sets with parameter `A + 1`,
`3 e^{-(A+1)p} ≤ e^{-Ap}`.  At `Z ∈ G`: `velocityChange_exists` (ii) gives the cutoff one,
`|ṽ - v| ≤ η` and `eq:occ` with `K C₂` at `Z̃`; `shiftImage_of_good` gives `S(Z̃) = Z` and
`Z̃ ∈ ShiftImage` with exponent `c₀`; for `t ∈ (0, T)`, `B⁺_i(s, Ψ_{s-t} Z) < 2 C_σ L^σ m M_1` near
`t` (`fixedCore_continuousAt_bPlusRow`), and (ii) at `(s, Ψ_{s-t} Z, tl s (Ψ_{s-t} Z))` with
`2 C_σ` and `C₂ = N/log 2` gives `CutoffNear`.  Risk M (bookkeeping of three exceptional sets
and the quantifier order of §3). -/
theorem fixedCore_origGood :
    ∃ K : ℝ, 0 < K ∧
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ σ₀ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧ 0 < σ₀ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
    ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ CΛ C₁ C₂ : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ Cσ : ℝ, ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ →
      ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
      ∀ t ∈ Icc (0 : ℝ) T, ∃ G : Set (Config N),
        Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
            ({Z | OccupationCondition β C₁ C₂ Z} \ G) ≤
          ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) ∧
        ∀ Z ∈ G, OccupationCondition β C₁ C₂ Z →
          e.orig N t (tl t Z) = Z ∧
          tl t Z ∈ ShiftImage e.sctx Kε (vlasovMeasure e.g t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N ∧
          OccupationCondition β C₁ (K * C₂) (tl t Z) ∧
          (t ∈ Ioo (0 : ℝ) T → ∀ Ψ : ℝ → Config N → Config N, IsParticleFlow Kε Ψ →
            e.CutoffNear Cb cc N Ψ t Z) := by
  sorry

end CoulombCutoff
