module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S2Law.Parameters
public import CoulombCutoff.Infra.Probability.BernsteinRow
public import CoulombCutoff.Long.S3Shift.RowsBAux

/-!
# Row bounds for `B` and `J`: `eq:rowsB` (rev3 §3.2)

Realises `eq:rowsB` of rev3 (L962-981, R3.3.4; node B.3.4): on `eq:occ`, with parameter `A`,
`max_i B_i ≾ m M_1` and `max_i J_i ≾ m² M_1/ε ≪ 1`. Route: `B_{ik}/m ≲ min(M, 1/(N m ε |u|))`
(`eq:projection`, dyadic summation), Bernstein (`bernstein_row_conditional`, A.I6.2) for `|u| > 1`,
binomial tails and `N m³ ≪ 1` for `|u| ≤ 1`, `eq:occ` up to speed `L^{-5}`, dyadic speeds with
`min(p, N η³ r³)/r ≤ p^{2/3} (N η³)^{1/3}`, and the exponent arithmetic of B.2.11.

Lean form: `μ = μ_t = g_t dz`, `t ∈ [0, T]`, `m = mLong`, `ε = cutoffScale`, `M_1 = M1Long`,
`p = pLong`; `≾` is `C_σ L^σ` for each `σ > 0` (D16); `≪ 1` is `≤ L^{-c₀}` with `c₀ > 0` fixed first
(from `largecost_inequalities`); "with parameter `A` on `eq:occ`" is: the set of configurations
satisfying `OccupationCondition β C₁ C₂` (any fixed occupation constants) but violating the
conclusions is `ParamExceptionalAt A p N μ`; `N ≥ N₀(A, σ, C₁, C₂, …)`. The constant `Cb > 0` of
`B, J` is arbitrary (`shift_domination` fixes a suitable one); `B, J` do not involve `K_ε`.
The last conjunct is the same bound for the enlarged majorant `B^+` ("we use the same estimates
with any fixed enlargement of the support", L957-958), needed in B.3.7.
Differs from the paper: the paper states the bounds with "`≾`" without naming the
`σ`-dependence of `N₀` (taken as above); D3 (outer measure).

Proof: `B_{ik} ≤ B^+_{ik}` (`AvgCtx.bPair_le_bPlusPair`) and `J_{ik} ≤ (m/ε) B_{ik}`
(`AvgCtx.jPair_le_bPair`) reduce all four conclusions to the row bound for `B^+`
(`rowsBPlus_core`, `RowsBAux.lean`) at `σ' = min(σ, c/4)`, with `c₀ = c/2` and `m² M_1/ε ≤ L^{-c}`
(`largecost_inequalities`); this is `rowsB_bound_of_pos`.
The ball factor `C₁` of `eq:occ` is assumed positive (as in the paper). For `C₁ ≤ 0` the balls
`B_{C₁η}(x)` are empty, `OccupationCondition β C₁ C₂` holds for every configuration (`C₂ ≥ 0`), and
the claim would be an unconditional row bound with probability `1 - e^{-Ap}`, which fails for
`y > 0` (with probability `≥ exp(-O(L^σ log N)) ≫ e^{-Ap}` some particle has `≳ L^σ` neighbours
within `ε` in position and `ε/m` in velocity, each contributing `≳ m M` to `B_i`); the hypothesis
`0 < C₁` was added by the orchestrator (DEVLOG), here and along the chain up to Proposition 5.

Main declarations: `rowsB_bound_of_pos`, `rowsB_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:rowsB`** (rev3 L962-981, R3.3.4; B.3.4), proved from `rowsBPlus_core`; restated as the
frozen `rowsB_bound`. -/
theorem rowsB_bound_of_pos :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A →
    ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ((∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤ lScale N ^ (-c₀)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)))} := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb C₁ C₂ hC₁
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  refine ⟨cL / 2, by positivity, ?_⟩
  intro σ hσ A hA
  set σ' := min σ (cL / 4) with hσ'
  have hσ'0 : 0 < σ' := lt_min hσ (by positivity)
  obtain ⟨C', N₁, H₁⟩ := rowsBPlus_core ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb C₁ C₂ hC₁ σ' hσ'0
    A hA
  set Cp := max C' 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  obtain ⟨N₂, hN₂⟩ := eventually_le_lScale_rpow Cp (show 0 < cL / 4 by positivity)
  refine ⟨Cp, max (max N₁ N₂) 1, ?_⟩
  intro f φ hsol N hN t ht
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1' : 1 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1'
  refine (measure_mono ?_).trans (H₁ f φ hsol N hN1 t ht)
  rintro Z ⟨hocc, hnot⟩
  refine ⟨hocc, fun hB => hnot ?_⟩
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set M₁ := M1Long β N with hM₁d
  set L := lScale N with hLd
  have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL1 : 1 ≤ L := Real.one_le_rpow (by exact_mod_cast hN1') (by norm_num)
  have hL0 : 0 < L := by linarith
  have hM₁ : 0 < M₁ := Real.rpow_pos_of_pos hL0 _
  have hmM : 0 ≤ m * M₁ := by positivity
  have hχ' : IsCutoffProfile cx.χ := hχ
  have hcont : ∀ z z' : Phase, Continuous fun s : ℝ => cx.relPos t (-s) z z' := fun z z' =>
    shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t z z'
  -- comparison of the rows
  have hbb : ∀ i, cx.bRow Cb ε m t Z i ≤ cx.bPlusRow Cb ε m t Z i := fun i =>
    Finset.sum_le_sum fun k _ =>
      cx.bPair_le_bPlusPair hχ' hCb.le hε N hm t (Z i) (Z k) (hcont _ _)
  have hjb : ∀ i, cx.jRow Cb ε m t Z i ≤ m / ε * cx.bRow Cb ε m t Z i := fun i => by
    unfold AvgCtx.jRow AvgCtx.bRow
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => cx.jPair_le_bPair hCb.le hε N hm t (Z i) (Z k) (hcont _ _)
  -- the bounds for `B^+`
  have hσσ : L ^ σ' ≤ L ^ σ := Real.rpow_le_rpow_of_exponent_le hL1 (min_le_left _ _)
  have hσc : L ^ σ' ≤ L ^ (cL / 4) := Real.rpow_le_rpow_of_exponent_le hL1 (min_le_right _ _)
  have hσ'0' : 0 ≤ L ^ σ' := (Real.rpow_pos_of_pos hL0 _).le
  have hP1 : ∀ i, cx.bPlusRow Cb ε m t Z i ≤ Cp * L ^ σ * (m * M₁) := fun i => by
    refine (hB i).trans (mul_le_mul_of_nonneg_right ?_ hmM)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ'0').trans
      (mul_le_mul_of_nonneg_left hσσ hCp0)
  have hP1' : ∀ i, cx.bPlusRow Cb ε m t Z i ≤ Cp * L ^ (cL / 4) * (m * M₁) := fun i => by
    refine (hB i).trans (mul_le_mul_of_nonneg_right ?_ hmM)
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ'0').trans
      (mul_le_mul_of_nonneg_left hσc hCp0)
  have hmε : 0 ≤ m / ε := by positivity
  refine ⟨fun i => (hbb i).trans (hP1 i), fun i => ?_, fun i => ?_, hP1⟩
  · calc cx.jRow Cb ε m t Z i ≤ m / ε * cx.bRow Cb ε m t Z i := hjb i
      _ ≤ m / ε * (Cp * L ^ σ * (m * M₁)) :=
          mul_le_mul_of_nonneg_left ((hbb i).trans (hP1 i)) hmε
      _ = Cp * L ^ σ * (m ^ 2 * M₁ / ε) := by ring
  · obtain ⟨-, -, h3, -⟩ := HL N hN1'
    set b := L ^ (cL / 4) with hb
    have hb0 : 0 < b := Real.rpow_pos_of_pos hL0 _
    have hLc : L ^ (-cL) = (b ^ 4)⁻¹ := by
      rw [Real.rpow_neg hL0.le, hb, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have hLc2 : L ^ (-(cL / 2)) = (b ^ 2)⁻¹ := by
      rw [Real.rpow_neg hL0.le, hb, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      ring_nf
    have hCb' : Cp ≤ b := hN₂ N hN2
    calc cx.jRow Cb ε m t Z i ≤ m / ε * cx.bRow Cb ε m t Z i := hjb i
      _ ≤ m / ε * (Cp * b * (m * M₁)) :=
          mul_le_mul_of_nonneg_left ((hbb i).trans (hP1' i)) hmε
      _ = Cp * b * (m ^ 2 * M₁ / ε) := by ring
      _ ≤ Cp * b * (b ^ 4)⁻¹ := by
          rw [← hLc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ b * b * (b ^ 4)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hCb' hb0.le
      _ = L ^ (-(cL / 2)) := by rw [hLc2]; field_simp

/-- **`eq:rowsB`** (rev3 L962-981, R3.3.4; B.3.4); the occupation ball factor `C₁` is positive
(see the module docstring). -/
theorem rowsB_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A →
    ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ((∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤ lScale N ^ (-c₀)) ∧
            (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)))} :=
  rowsB_bound_of_pos

end CoulombCutoff
