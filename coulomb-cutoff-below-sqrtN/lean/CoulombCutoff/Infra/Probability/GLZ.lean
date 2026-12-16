module

public import CoulombCutoff.Infra.Probability.GLZGram

/-!
# Giné--Latała--Zinn moment inequality, decoupled form

Realises [GLZ, Theorem 3.3] as used for `eq:glz` of rev4 (R4.3.2; node A.I6.4), for the
*decoupled* sum `N⁻¹ ∑_{i,j ≤ N} H(z_i, z'_j)` with `(z_i)`, `(z'_j)` independent i.i.d. `μ`:
`‖·‖_q ≤ C (√q ‖H‖₂ + q ‖H‖_op + q^{3/2} N^{-1/2} ‖H‖_row + q² N^{-1} ‖H‖_∞)`, `q ≥ 2`,
with an absolute constant `C`, for symmetric `H` with `∫ H(z, z') dμ(z') = 0` for every `z`.
Differs from the paper: centring is required for every `z` (the paper: almost every); `H` is
symmetric and jointly measurable.

Route (DECOMPOSE, `harness/notes/A.I6.4.md`; differs from [GLZ]): Rosenthal--Pinelis in sum form
(`rosenthal_sum_moment`, elementary leave-one-out proof) conditionally on the second sample
(Step A, `glz_cond_rosenthal`) and on the first (Step B, `glz_row_rosenthal`), interpolation and
Young's inequality instead of the maximal terms, and the column moment bound `glz_Z_moment`
(Gram kernel, random partition and absorption) instead of Talagrand's inequality.
Main declarations: `glz_decoupled_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- Decoupled GLZ (R4.3.2, A.I6.4): an absolute constant `C` bounds the `L^q` norm of the
decoupled normalised U-statistic by the four-norm expression of `eq:glz`. -/
theorem glz_decoupled_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0),
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j))
          (ENNReal.ofReal q)
          ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => μ))) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  obtain ⟨cA, hcA, hA⟩ := glz_cond_rosenthal.{u}
  obtain ⟨cB, hcB, hB⟩ := glz_row_rosenthal.{u}
  obtain ⟨cD, hcD, hD⟩ := glz_Z_moment.{u}
  have hK : 0 < cA * (cD + 7 * cB) := by positivity
  refine ⟨cA * (cD + 7 * cB), hK, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hsup : supNorm H < ⊤
  swap
  · have htop : supNorm H = ⊤ := not_lt_top_iff.1 hsup
    have h1 : ENNReal.ofReal (q ^ 2 / N) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have h2 : ENNReal.ofReal (cA * (cD + 7 * cB)) ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
    rw [htop, ENNReal.mul_top h1, add_top, ENNReal.mul_top h2]
    exact le_top
  obtain ⟨B, hB0⟩ : ∃ B : ℝ, ∀ z z', |H z z'| ≤ B := by
    refine ⟨(supNorm H).toReal, fun z z' => ?_⟩
    have h1 : ‖H z z'‖ₑ ≤ supNorm H := le_iSup₂_of_le z z' le_rfl
    have := ENNReal.toReal_mono hsup.ne h1
    simpa using this
  have hHint : ∀ y : α, Integrable (fun z => H z y) μ := fun y =>
    Integrable.of_bound
      (hm.comp (measurable_id.prodMk measurable_const (α := α) (β := α))).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun z => by simpa using hB0 z y)
  have hFm : Measurable (Function.uncurry fun (z : α) (y : Fin N → α) => ∑ j, H z (y j)) := by
    show Measurable (fun p : α × (Fin N → α) => ∑ j, H p.1 (p.2 j))
    exact Finset.measurable_sum _ fun j _ =>
      hm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hFb : ∀ (z : α) (y : Fin N → α), |∑ j, H z (y j)| ≤ N * B := by
    intro z y
    calc |∑ j, H z (y j)| ≤ ∑ j, |H z (y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, B := Finset.sum_le_sum fun j _ => hB0 z (y j)
      _ = N * B := by simp
  have hFc : ∀ y : Fin N → α, ∫ z, ∑ j, H z (y j) ∂μ = 0 := by
    intro y
    rw [integral_finsetSum _ (fun j _ => hHint (y j))]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsym : ∀ z, H z (y j) = H (y j) z := fun z => hs _ _
    simp_rw [hsym]
    exact hc (y j)
  have h1 := hA α μ (Fin N → α) (Measure.pi fun _ : Fin N => μ) N Finset.univ
    (fun z y => ∑ j, H z (y j)) hFm (N * B) hFb hFc q hq
  have h2 := hB α μ N Finset.univ H hm B hB0 hc q hq
  have h3 := glz_interp_row μ H hm hq
  have h4 := glz_interp_sup μ H hm hq
  have h5 := hD α μ N hN q hq H hm hs hc hsup Finset.univ
  have h6 := glz_assembly_arith hq N hcA.le hcB.le hcD.le _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  exact glz_normalize _ _ hq hN _ _ _ _ _ h6

end CoulombCutoff
