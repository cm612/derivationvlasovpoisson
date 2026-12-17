module

public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Infra.Probability.Bernstein
public import CoulombCutoff.Infra.Probability.Undecouple
public import CoulombCutoff.Infra.Probability.Norms

/-!
# Conventions of rev3 Sections 2-4: parameters `A`, assumptions of Theorem 1, Bernstein, GLZ

Realises the conventions of rev3 §2.2 (L646-650, "valid with parameter `A`"), the Bernstein
convention (R3.2.9, L804-809) and `eq:glz` (R3.2.10, L811-819); node B.2.14.

* `ParamExceptionalAt A p N μ S`: the exceptional set `S` has (outer) `μ^{⊗N}`-measure at most
  `e^{-A p}` ("valid with parameter `A`", L646-648; `p = pLong β κ N` in rev3, a free parameter
  here so that the definition serves every scale). `ParamExceptional` of Stage A is the case
  `p = pScale N`;
* `LongData`: the standing hypotheses of Propositions 5 and 6 on the parameters and the datum
  (as written inline in `LogCorrectionStatement`, `PathsStatement`);
* `LongSolution`: the standing hypotheses on the solution `f` and its characteristics `φ`
  ("assumptions of Theorem 1", extended range with `DispersionHyp`, D17);
* `bernstein_convention`: sums of independent variables in `[0, b]` with total expectation `u`
  are `≤ C_A (u + p b)` outside probability `e^{-A p}` (an instance of `bernstein_sum_le_param`);
* `glz_convention`: `eq:glz` for `N⁻¹ ∑_{i<j} H(z_i, z_j)` (an instance of
  `glz_undecoupled_moment`).

Differs from the paper: "`O_A`" is `C_A` with `C_A` chosen after `A` only; the statements for the
`L^q`-norm are in `ℝ≥0∞` (`eLpNorm`, `HNorm2`, ... as in Stage A), so no junk values for infinite
norms (D3-style).

Main declarations: `ParamExceptionalAt`, `LongData`, `LongSolution`, `bernstein_convention`,
`glz_convention`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- "Valid with parameter `A`" (rev3 L646-648; B.2.14): the exceptional set `S ⊆ Config N` has
`μ^{⊗N}`-(outer) measure at most `e^{-A p}`. -/
def ParamExceptionalAt (A p : ℝ) (N : ℕ) (μ : Measure Phase) (S : Set (Config N)) : Prop :=
  Measure.pi (fun _ : Fin N => μ) S ≤ ENNReal.ofReal (Real.exp (-(A * p)))

/-- The standing hypotheses of rev3 §§2-4 on the parameters and the datum (B.2.14): sign
`ω = ±1`, `T > 0`, `β ∈ [1/2, 14/25]`, `c > 0` (the constant of `eq:disp`), `κ ∈ (0, 10^{-5})`
(L610), a datum `(W, n, f_in)` of `eq:data`, a mollifier `ϕ` and an admissible `C_g` of `eq:g`. -/
structure LongData (ω T β c κ : ℝ) (W : Phase → ℝ) (n : ℝ) (fin : Phase → ℝ)
    (ϕ : Phase → ℝ) (Cg : ℝ) : Prop where
  /-- `ω ∈ {1, -1}`. -/
  sign : ω ∈ ({1, -1} : Set ℝ)
  /-- `T > 0`. -/
  time_pos : 0 < T
  /-- `β ∈ [1/2, 14/25]`. -/
  beta_mem : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- `0 < κ < 10^{-5}`. -/
  kappa_mem : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)
  /-- The datum satisfies `eq:data`. -/
  datum : IsLongDatum W n fin
  /-- `ϕ` is a mollifier. -/
  mollifier : IsMollifier ϕ
  /-- `C_g` is admissible in `eq:g`. -/
  mollifierConstant : MollifierConstant ϕ Cg W fin

/-- The standing hypotheses on the solution (B.2.14): `f` is a classical solution with
`f 0 = f_in`, `β ≤ 67/120` or `eq:disp` holds with constant `c` on `[0, T]` (D17), and `φ` is a
family of characteristics of `f`. -/
structure LongSolution (ω T β c : ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : Prop where
  /-- `f` is a classical solution of `eq:VP`. -/
  solution : IsClassicalVPSolution ω f
  /-- `f(0) = f_in`. -/
  initial : f 0 = fin
  /-- `β ≤ 67/120` or `eq:disp`. -/
  dispersion : β ≤ 67 / 120 ∨ DispersionHyp ω f T c
  /-- `φ` are the characteristics of `f`. -/
  characteristic : IsVlasovCharacteristic ω f φ

/-- **Bernstein convention** (rev3 L804-809, R3.2.9; B.2.14): for every `A ≥ 1` there is `C_A`
such that for independent `X_i ∈ [0, b]` and `p, b > 0`, `∑ X_i ≤ C_A (∑ E X_i + p b)` outside
probability `e^{-A p}` ("`O_A(u + p b)` with parameter `A`"). Instance of
`bernstein_sum_le_param` (`C_A = 2`). -/
theorem bernstein_convention :
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ) (b p : ℝ), 0 < b → 0 < p →
      (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) b) →
      P {ω | C * (∑ i, ∫ ω', X i ω' ∂P + A * (p * b)) < ∑ i, X i ω} ≤
        ENNReal.ofReal (Real.exp (-(A * p))) := by
  intro A hA
  refine ⟨2, ?_⟩
  intro Ω _ P _ n X b p hb hp hm hi hbd
  refine le_trans (measure_mono ?_) (bernstein_sum_le_param P X b hb hm hi hbd A p (by linarith) hp.le)
  intro ω hω
  have : 2 * (∑ i, ∫ ω', X i ω' ∂P + A * (p * b)) < ∑ i, X i ω := hω
  show 2 * (∑ i, ∫ ω', X i ω' ∂P + A * p * b) ≤ ∑ i, X i ω
  rw [mul_assoc]; exact this.le

/-- **`eq:glz`** (rev3 L811-819, R3.2.10; B.2.14): for a symmetric `H` of mean zero in each
variable and `q ≥ 2`, `‖N⁻¹ ∑_{i<j} H(z_i, z_j)‖_q ≲ √q ‖H‖₂ + q ‖H‖_op +
q^{3/2} N^{-1/2} ‖H‖_{row,2} + q² N^{-1} ‖H‖_∞` with an absolute constant; the operator norm
acts on `L²(μ)`. Instance of `glz_undecoupled_moment`. -/
theorem glz_convention :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ), 1 ≤ N → ∀ q : ℝ, 2 ≤ q → ∀ H : α → α → ℝ, Measurable (Function.uncurry H) →
      (∀ z z', H z z' = H z' z) → (∀ z, ∫ z', H z z' ∂μ = 0) →
      eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j))
          (ENNReal.ofReal q) (Measure.pi (fun _ : Fin N => μ)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  obtain ⟨C, hC, h⟩ := glz_undecoupled_moment.{u}
  exact ⟨C, hC, fun α _ μ _ N hN q hq H hm hs hc => h α μ N hN q hq H hm hs hc⟩

end CoulombCutoff
