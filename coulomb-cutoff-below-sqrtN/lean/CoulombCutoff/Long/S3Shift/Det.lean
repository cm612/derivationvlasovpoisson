module

public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S3Shift.Quadrows
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The Jacobian of the change of variables: `eq:det` (rev3 §3.3)

Realises `eq:det` of rev3 (L1020-1036, R3.3.8; node B.3.8): on the image of the good set, with
`S(Z) = Z - (0, d(Z))` (in the new variables), `G_t(Z) = ∏ g_t(z_i)`,
`log [G_t(S Z) det DS(Z) / G_t(Z)] = -∑_{i≠k} h(z_i, z_k) + o(p)`,
`h(z_i, z_k) = ψ_t(z_i)·d_{ik} + div_{v_i} d_{ik}`, and `∫ h(z, y) dμ_t(z) = 0` by integration by
parts. Route: `D_v d` has operator norm `≲ max_i J_i ≪ 1` and squared Hilbert-Schmidt norm
`≲ ∑ J_i²`; higher traces by `eq:quadrows`, the density remainder by `eq:score`.

Lean form:
* `ShiftGood c ...`: the good set of §3.2 (the conclusions of `eq:rowsB` for `B, B^+, J`,
  `eq:quadrows` and `eq:occ`) in the original variables `Z`, with the parameters
  `σ, C_σ, c₀, C₁, C₂` of `rowsB_bound`, `quadrows_bound`;
* `hShift` is `h`; `div_{v_i}` is the trace of `fderiv` in the velocity of the first point;
* `det_expansion`: for `N ≥ N₀(δ)` and a point `Z̃` of the image of the good set (`S(Z̃)` good and
  `max_i |ṽ_i - v_i| ≤ η`, the bound of `velocityChange_exists`), `det DS(Z̃) > 0` and the
  logarithm differs from `-∑_{i≠k} h` by at most `δ p` (`o(p)` read literally: for every `δ > 0`);
  `σ` is small (`σ ≤ σ₀`) so that `C_σ L^σ m M_1 ≪ η`; `S` is `shiftInverse` and `DS` the Fréchet
  derivative on `Config N`; `ContinuousLinearMap.det` is its determinant;
* `hShift_integral_zero`: `∫ h(z, y) dμ_t(z) = 0` for every `y`.
Differs from the paper: `o(p)` is made uniform in the good set; the intermediate bounds on `D_v d`
(operator norm `≲ max J_i`, Hilbert-Schmidt `≲ ∑ J_i²`) are consequences of `shift_domination`
(B.3.3) and are not restated; no cutoff factor is needed on the image (it equals one there,
`velocityChange_exists`).

Main declarations: `ShiftGood`, `hShift`, `det_expansion`, `hShift_integral_zero`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The good set of §3.2 in the original variables (rev3 L962-998; B.3.8): `eq:occ` with
constants `C₁, C₂`, the bounds of `eq:rowsB` (for `B, B^+, J`) with `C_σ L^σ` and the exponent
`c₀`, and those of `eq:quadrows` for the enlarged rows `B^{enl}, J^{enl}` (support `|R| ≤ 8m`,
rev3 L959 and L1033-1034: they control the rows at the new points `Z̃`, `|ṽ - v| ≤ η`). -/
def ShiftGood (c : AvgCtx) (β κ Cb σ Cσ c₀ C₁ C₂ t : ℝ) {N : ℕ} (Z : Config N) : Prop :=
  OccupationCondition β C₁ C₂ Z ∧
  (∀ i, c.bRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤
      Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
  (∀ i, c.bPlusRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤
      Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
  (∀ i, c.jRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤
      Cσ * lScale N ^ σ * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N)) ∧
  (∀ i, c.jRow Cb (cutoffScale β N) (mLong β κ N) t Z i ≤ lScale N ^ (-c₀)) ∧
  (∑ i, (c.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i +
      c.jRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i) ^ 2 ≤ lScale N ^ (-c₀) * pLong β κ N) ∧
  ∑ i, c.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i ^ 2 ≤ 1

/-- `h(z, y) = ψ_t(z)·d(z, y) + div_v d(z, y)` (rev3 `eq:det`, L1026-1027; B.3.8), `ψ_t = score g t`,
`div_v` the trace of the derivative in the velocity of the first point. -/
noncomputable def hShift (c : AvgCtx) (Kε : Pos → Pos) (g : ℝ → Phase → ℝ) (N : ℕ) (m t : ℝ)
    (z y : Phase) : ℝ :=
  inner ℝ (score g t z) (c.dPair Kε N m t z y) +
    LinearMap.trace ℝ Pos (fderiv ℝ (fun v : Pos => c.dPair Kε N m t (z.1, v) y) z.2).toLinearMap

/-- **`eq:det`** (rev3 L1020-1036, R3.3.8; B.3.8), at points `Z̃` where every pair map `d_{ik}` is
differentiable (`K_ε` is only Lipschitz; the transfer handles the null set of the other points by
Rademacher, DEVLOG). -/
theorem det_expansion :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ c₀ C₁ C₂ : ℝ, 0 < c₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Zt : Config N,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       ShiftGood c' β κ Cb σ Cσ c₀ C₁ C₂ t (shiftInverse c' Kε (mLong β κ N) t Zt) →
       (∀ i, ‖(Zt i).2 - (shiftInverse c' Kε (mLong β κ N) t Zt i).2‖ ≤ etaScale β N) →
       (∀ i k, i ≠ k → DifferentiableAt ℝ
          (fun p : Phase × Phase => c'.dPair Kε N (mLong β κ N) t p.1 p.2) (Zt i, Zt k)) →
         0 < ContinuousLinearMap.det (fderiv ℝ (shiftInverse c' Kε (mLong β κ N) t) Zt) ∧
         |Real.log ((∏ i, referenceDensity ϕ Cg W fin φ N t
                (shiftInverse c' Kε (mLong β κ N) t Zt i)) *
              ContinuousLinearMap.det (fderiv ℝ (shiftInverse c' Kε (mLong β κ N) t) Zt) /
              (∏ i, referenceDensity ϕ Cg W fin φ N t (Zt i))) +
            ∑ i, ∑ k ∈ Finset.univ.erase i,
              hShift c' Kε (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t (Zt i) (Zt k)| ≤
           δ * pLong β κ N) := by
  sorry

/-- **`∫ h(z, y) dμ_t(z) = 0`** (rev3 L1035-1036, R3.3.8; B.3.8): integration by parts in `v`,
since `ψ_t g_t = ∇_v g_t`. -/
theorem hShift_integral_zero :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y : Phase,
      ∫ z, hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) = 0 := by
  sorry

end CoulombCutoff
