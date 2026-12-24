module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Comparison.Scalar

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal
variable {N : ℕ}

/-- (LW2-16) Assembly of the per-step bounds into the final bound (real arithmetic).  For the per-step bounds of LW2-7, LW2-10, LW2-11, LW2-14, namely, for a step of length `ℓ`:
`2 Cfar k² D ℓ + Csmall L³ k (s² + sD) + Csize p Ccross L^K s² (1 + ℓ/gR) + Cg L^{K+3} (Csize p)(s² + sD + s³/W)`, plus `(Cs + Cg) Ymix` with `Ymix ≤ Y` (LW2-8 and the mixed terms of LW2-6, LW2-14), the sum over the lengths `ℓs` of the steps is at most
`C L^{K+3} ( Y + k² D H + (H/D) k (s² + sD + s³/W) )`, using `∑ ℓ ≤ H`, `#steps ≤ ∑ℓ/(c₁c₀D) + 1 ≤ (1/(c₁c₀)+1) H/D` (`D ≤ H`, so `1 ≤ H/D`), `p ≤ k/Cstar`, `ℓ ≤ D ≤ gR` so `1 + ℓ/gR ≤ 2` (`L ≥ 1` for `N ≥ 2`), `L ≥ 1`.
Pure bookkeeping (`List.sum_map_le`, `List.sum_map_mul_left`).  [~70 lines] -/
theorem lw_assembly (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cs Cfar Csmall Ccross Cg Csize Cstar c₀ c₁ : ℝ) (K : ℕ)
    (hpos : 0 < Cs ∧ 0 < Cfar ∧ 0 < Csmall ∧ 0 < Ccross ∧ 0 < Cg ∧ 0 < Csize ∧ 0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (k Y Ymix : ℝ) (ℓs : List ℝ),
      Cstar * likelihoodScale δ N ≤ k → 0 ≤ Ymix → Ymix ≤ Y →
      (∀ x ∈ ℓs, 0 ≤ x ∧ x ≤ c₁*c₀*spacingD N) → ℓs.sum ≤ blockH N → (ℓs.length:ℝ) ≤ ℓs.sum/(c₁*c₀*spacingD N) + 1 →
      (ℓs.map (fun ℓ => 2*(Cfar*k^2*spacingD N*ℓ) + Csmall*(logScale N)^3*k*((scatterS δ N)^2+scatterS δ N*spacingD N) +
        Csize*likelihoodScale δ N*(Ccross*logScale N^K*(scatterS δ N)^2*(1+ℓ/groupRadius N)) +
        Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))).sum +
        (Cs + Cg) * Ymix ≤
      C*logScale N^(K+3)*(Y+k^2*spacingD N*blockH N+(blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  obtain ⟨C,hC,hbound⟩ := lw_sum_scalar Cs Cfar Csmall Ccross Cg Csize Cstar c₀ c₁ hpos
  refine ⟨C,hC,?_⟩
  intro N hN k Y Ymix ℓs hk hYm hYY hstep hsum hcount
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hD1 : spacingD N ≤ 1 := by
    unfold spacingD
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hDH : spacingD N ≤ blockH N := by
    have h : Real.sqrt (spacingD N) ≤ 1 := Real.sqrt_le_one.mpr hD1
    have h2 : (Real.sqrt (spacingD N))^2 = spacingD N := Real.sq_sqrt hD.le
    have h3 := Real.sqrt_nonneg (spacingD N)
    show spacingD N ≤ blockH N
    unfold blockH
    nlinarith
  have hL : 1 ≤ logScale N := by
    unfold logScale
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hW : 0 < bumpW δ N := by unfold bumpW; positivity
  have hs : 0 ≤ scatterS δ N := Real.sqrt_nonneg _
  have hp : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  exact hbound (logScale N) (spacingD N) (blockH N) (bumpW δ N) (scatterS δ N)
    (likelihoodScale δ N) k Y Ymix K ℓs hL hD hDH hW hs hp hk hYm hYY hstep hsum hcount

end RepulsiveChaos.BlockTestSplit
