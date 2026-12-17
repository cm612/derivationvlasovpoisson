module

public import CoulombCutoff.Long.S3Shift.Det
public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Infra.Probability.Laplace
public import CoulombCutoff.Infra.Probability.BernsteinRow
public import CoulombCutoff.Long.S2Law.Disjoint

/-!
# Exponential estimate for the linear term (rev3 §3.3)

Realises the paragraph "We give the exponential estimate for the linear term" of rev3
(L1038-1067, R3.3.9; node B.3.9): choose `b̂ = N^{o(1)} b` dominating `|h|` and put
`H(y, y') = N ∫ b̂(z, y) b̂(z, y') dμ(z)`. On the image we can require
`max_i ∑_{k≠i} H(z_i, z_k) ≪ 1` (Bernstein at the original points); also
`∑_k H(z_k, z_k) ≾ m³/ε² ≪ p`. For any fixed real `c'` the integral of
`exp(c' ∑_{i≠k} h_{ik})` over this image against `G_t` is at most `e^{o(p)}`. Route: Jensen
reduces to two colour classes `I, J` (exponent `4c' ∑_{i∈I, k∈J} h_{ik}`); given `J` the
`X_i = 4c' ∑_{k∈J} h_{ik}` are independent and centred with `|X_i| ≪ 1`;
`e^x ≤ 1 + x + 2x²` (`|x| ≤ 1`, `exp_le_one_add_add_two_mul_sq`, A.I6.11) and `1 + x + 2x² > 0`
(`eq:mgf`); the `I` variables are integrated out giving `exp(C_{c'} ∑_{k,l∈J} H_{kl})`; the
off-diagonal sum has bounded exponential integral by Lemma 10 with `n = ⌈u⌉` (tail `≤ L^{-cu}`);
the diagonal sum is `≪ p`.

Lean form: the paper's claims are separate statements, with `b̂ = C_Λ L^σ (B + J)` (pair
kernels `bPair + jPair`, `σ > 0` small, `C_Λ` a constant) at the new points and its enlargement
`b̂⁺ = C_Λ L^σ (B⁺ + J⁺)` (`bPairEnl + jPairEnl`, support `|R| ≤ 8m`) at the original points:
* `hShift_dominated`: for a suitable `Cb`, `|h(z, y)| ≤ C_Λ L^σ (B + J)(z, y)` (the choice of `b̂`;
  from `eq:score`, `shift_domination`);
* `H_row_bound`: "Bernstein gives the assertion at the original points": with parameter `A` on
  `eq:occ`, `max_i ∑_{k≠i} H⁺(z_i, z_k) ≤ L^{-c₀}` for the enlarged kernel
  `H⁺ = N ∫ b̂⁺ b̂⁺ dμ`; `σ₀` and `c₀` are chosen before `σ ∈ (0, σ₀]` and `C_Λ` (the row sum is
  `≈ C_Λ² L^{2σ} × L^{-c}`, so the bound fails for large `σ`: `b̂ = N^{o(1)} b` is read as "`σ`
  small, chosen after `c₀`");
* `shiftImage_of_good`: "enlarge the majorants at the original points as above": if `Z` is good
  (`ShiftGood`, enlarged `H⁺` rows `≤ L^{-c₀}`) and `Z̃ = (x_i, v_i + d_i(Z̃))` with
  `|ṽ_i - v_i| ≤ η`, then `S(Z̃) = Z` and `Z̃ ∈ ShiftImage` (with exponent `c₀/2`): the reference
  positions move by `O(m η) ≪ ε` for `|s| ≤ m`, so `b̂(z, z̃_i) ≤ 3 b̂⁺(z, z_i)`. This is the link from
  the good set in the original variables to the image used below (G13);
* `H_diag_bound`: `H(z, z) ≤ C L^{σ' + 2σ} m³/(N ε²)` for every `z` and `σ' > 0`, so
  `∑_k H(z_k, z_k) ≲ L^{σ'+2σ} m³/ε²`;
* `exp_linear_term_le`: for every `c' ∈ ℝ`, `δ > 0` and `N ≥ N₀`, the lower integral over the image
  `{Z̃ : S(Z̃) good, |ṽ - v| ≤ η, max_i ∑_{k≠i} H(z̃_i, z̃_k) ≤ L^{-c₀}}` of `exp(c' ∑_{i≠k} h)`
  against `G_t = (g_t dz)^{⊗N}` is at most `e^{δ p}` (`e^{o(p)}`, literally). `|h| ≤ b̂` is a
  hypothesis (it is the definition of `b̂`; satisfiable by `hShift_dominated`).
Differs from the paper: `o(p)` literal; the enlargement is the fixed doubling `4m ↦ 8m` of the
support; D3 (lower integral).

Main declarations: `bHat`, `bHatEnl`, `Hker`, `ShiftImage`, `hShift_dominated`, `H_row_bound`,
`shiftImage_of_good`, `H_diag_bound`, `exp_linear_term_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `b̂ = Λ (B + J)`, the majorant of `|h|` (rev3 L1041; B.3.9). -/
noncomputable def bHat (c : AvgCtx) (Cb ε Λ : ℝ) (N : ℕ) (m t : ℝ) (z y : Phase) : ℝ :=
  Λ * (c.bPair Cb ε N m t z y + c.jPair Cb ε N m t z y)

/-- The enlarged majorant `b̂⁺ = Λ (B⁺ + J⁺)` at the original points, support `|R| ≤ 8m`
(rev3 L1045-1046, "enlarge the majorants at the original points as above"; B.3.9). -/
noncomputable def bHatEnl (c : AvgCtx) (Cb ε Λ : ℝ) (N : ℕ) (m t : ℝ) (z y : Phase) : ℝ :=
  Λ * (c.bPairEnl Cb ε N m t z y + c.jPairEnl Cb ε N m t z y)

/-- `H(y, y') = N ∫ b̂(z, y) b̂(z, y') dμ(z)` (rev3 L1041-1042; B.3.9). -/
noncomputable def Hker (μ : Measure Phase) (N : ℕ) (bh : Phase → Phase → ℝ) (y y' : Phase) : ℝ :=
  (N : ℝ) * ∫ z, bh z y * bh z y' ∂μ

/-- The image of the good set (rev3 L1043-1044, L1069; B.3.9): the points `Z̃` of the new variables
with `S(Z̃)` good (`ShiftGood`), `max_i |ṽ_i - v_i| ≤ η` and `max_i ∑_{k≠i} H(z̃_i, z̃_k) ≤ L^{-c₀}`,
`H` built from `b̂ = (C_Λ L^σ)(B + J)` and `μ` ("on the image we can require ..."). Good original
configurations are mapped into it by `shiftImage_of_good`. -/
def ShiftImage (c : AvgCtx) (Kε : Pos → Pos) (μ : Measure Phase) (β κ Cb σ Cσ c₀ C₁ C₂ CΛ t : ℝ)
    (N : ℕ) : Set (Config N) :=
  {Zt | ShiftGood c β κ Cb σ Cσ c₀ C₁ C₂ t (shiftInverse c Kε (mLong β κ N) t Zt) ∧
    (∀ i, ‖(Zt i).2 - (shiftInverse c Kε (mLong β κ N) t Zt i).2‖ ≤ etaScale β N) ∧
    (∀ i, ∑ k ∈ Finset.univ.erase i,
      Hker μ N (bHat c Cb (cutoffScale β N) (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Zt i) (Zt k) ≤
        lScale N ^ (-c₀))}

/-- **Choice of `b̂`** (rev3 L1041; B.3.9): for suitable `Cb`, `|h| ≤ C_Λ L^σ (B + J)`. -/
theorem hShift_dominated :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ σ : ℝ, 0 < σ → ∃ CΛ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z y : Phase,
      |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
        bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
          (CΛ * lScale N ^ σ) N (mLong β κ N) t z y := by
  sorry

/-- **Row sums of the enlarged `H`** (rev3 L1043-1050; B.3.9): "enlarge the majorants at the original
points ... The enlarged kernel has row integral `≾ m⁴/N` and supremum `≾ m³/(N ε²)` by `eq:bj`.
Bernstein gives the assertion at the original points": there are `σ₀, c₀ > 0` such that for
`σ ∈ (0, σ₀]`, every `C_Λ`, with parameter `A` on `eq:occ`,
`max_i ∑_{k≠i} H⁺(z_i, z_k) ≤ L^{-c₀}`, `H⁺` built from `b̂⁺ = C_Λ L^σ (B⁺ + J⁺)`. -/
theorem H_row_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ c₀ : ℝ, 0 < σ₀ ∧ 0 < c₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ CΛ C₁ C₂ : ℝ,
    0 < C₁ → ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ (∀ i, ∑ k ∈ Finset.univ.erase i,
              Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
                (bHatEnl (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
                  (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) ≤ lScale N ^ (-c₀))} := by
  sorry

/-- **From the good set to the image** (rev3 L1043-1047 with L1008-1010; B.3.9): if `Z` is good
(`ShiftGood` with exponent `c₀`, and the enlarged `H⁺` rows at `Z` are `≤ L^{-c₀}`), and
`Z̃ = (x_i, v_i + d_i(Z̃))` (`eq:inverse` where the cutoff is one) with `max_i |ṽ_i - v_i| ≤ η`, then
`S(Z̃) = Z` and `Z̃ ∈ ShiftImage` with exponent `c₀/2`. Route: for `|s| ≤ m` the reference positions
of `z̃_i` and `z_i` differ by `O(m η) ≤ ε/4` (`N ≥ N₀`), so `B(z, z̃_i) ≤ (16/9) B⁺(z, z_i)`,
`J(z, z̃_i) ≤ (64/27) J⁺(z, z_i)`, hence `H(z̃_i, z̃_k) ≤ 9 H⁺(z_i, z_k)` and
`9 L^{-c₀} ≤ L^{-c₀/2}`. -/
theorem shiftImage_of_good :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∀ σ Cσ c₀ C₁ C₂ CΛ : ℝ, 0 < c₀ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z Zt : Config N,
      ShiftGood (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) β κ Cb σ Cσ c₀ C₁ C₂ t Z →
      (∀ i, ∑ k ∈ Finset.univ.erase i,
          Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
            (bHatEnl (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
              (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) ≤ lScale N ^ (-c₀)) →
      (∀ i, (Zt i).1 = (Z i).1 ∧ (Zt i).2 = (Z i).2 +
          velocityShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t
            Zt i) →
      (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ etaScale β N) →
        shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t Zt =
            Z ∧
          Zt ∈ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ (c₀ / 2) C₁ C₂ CΛ t N := by
  sorry

/-- **Diagonal of `H`** (rev3 L1050-1051; B.3.9): `H(z, z) ≤ C_σ L^σ m³/(N ε²)`, hence
`∑_k H(z_k, z_k) ≾ m³/ε² ≪ p`. Deterministic (from `eq:bj`). -/
theorem H_diag_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ CΛ : ℝ, ∀ σ' : ℝ, 0 < σ' → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
          (bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t) z z ≤
        Cσ * lScale N ^ (σ' + 2 * σ) * (mLong β κ N ^ 3 / ((N : ℝ) * cutoffScale β N ^ 2)) := by
  sorry

/-- **Exponential estimate for the linear term** (rev3 L1056-1067, R3.3.9; B.3.9). -/
theorem exp_linear_term_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ CΛ c₀ C₁ C₂ : ℝ, 0 < c₀ →
    ∀ c' : ℝ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z y : Phase,
        |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
          bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t z y) →
      ∫⁻ Zt in ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N,
          ENNReal.ofReal (Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i,
            hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
              (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t (Zt i) (Zt k)))
          ∂(Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
        ENNReal.ofReal (Real.exp (δ * pLong β κ N)) := by
  sorry

end CoulombCutoff
