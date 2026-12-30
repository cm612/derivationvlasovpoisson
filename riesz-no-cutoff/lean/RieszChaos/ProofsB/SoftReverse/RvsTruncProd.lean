module

public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Norm of `iteratedFDeriv` of `F ∘ L` for a one-dimensional `F` and a functional `L`
of norm at most `1`, from a uniform bound on the derivatives of `F`. -/
lemma rvsTruncProj_norm_le {s : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F)
    (L : (Fin s → ℝ) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (M : ℝ)
    (hM : ∀ i, i ≤ 3 → ∀ t, ‖iteratedDeriv i F t‖ ≤ M)
    (i : ℕ) (hi : i ≤ 3) (y : Fin s → ℝ) :
    ‖iteratedFDeriv ℝ i (F ∘ L) y‖ ≤ M := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hF y (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _j : Fin i, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  have h1 : ‖iteratedFDeriv ℝ i F (L y)‖ ≤ M := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hM i hi _
  have h0 : 0 ≤ ‖iteratedFDeriv ℝ i F (L y)‖ := norm_nonneg _
  have hMnn : 0 ≤ M := (h0.trans h1)
  calc ‖iteratedFDeriv ℝ i F (L y)‖ * ∏ _j : Fin i, ‖(fun _ : Fin i => L) _j‖
      ≤ M * 1 := mul_le_mul h1 hprod (by positivity) hMnn
    _ = M := mul_one M

/-- The bound on the derivatives of `t ↦ g_A (c − t)` from the bound on those of `g_A`. -/
lemma rvsTruncReflect_iter_norm (A c K : ℝ)
    (hK : ∀ k, k ≤ 3 → ∀ x, ‖iteratedDeriv k (rvsTruncGA A) x‖ ≤ K)
    (i : ℕ) (hi : i ≤ 3) (t : ℝ) :
    ‖iteratedDeriv i (fun z => rvsTruncGA A (c - z)) t‖ ≤ K := by
  have h := congrFun (iteratedDeriv_comp_const_sub (n := i) (f := rvsTruncGA A) (s := c)) t
  rw [h, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hK i hi _

/-- Uniform constant `K` (absolute), `T3`: for `A ≥ 1`, `|σ|, |σ'| ≤ 1`, coordinates `r, r'`,
the single and product test functions on `Fin s → ℝ` satisfy the stated bounds. -/
theorem rvsTruncProd_spec : ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℕ) (A : ℝ), 1 ≤ A →
    ∀ (c c' σ σ' : ℝ), |σ| ≤ 1 → |σ'| ≤ 1 → ∀ (r r' : Fin s) (y : Fin s → ℝ),
      ‖iteratedFDeriv ℝ 3 (fun y : Fin s → ℝ => rvsTruncGA A (c - σ * y r)) y‖ ≤ K * A ∧
      ContDiff ℝ 3 (fun y : Fin s → ℝ => rvsTruncGA A (c - σ * y r) * rvsTruncGA A (c' - σ' * y r')) ∧
      |rvsTruncGA A (c - σ * y r) * rvsTruncGA A (c' - σ' * y r')| ≤ 4 * A ^ 2 ∧
      ‖iteratedFDeriv ℝ 3 (fun y : Fin s → ℝ =>
          rvsTruncGA A (c - σ * y r) * rvsTruncGA A (c' - σ' * y r')) y‖ ≤ 8 * K ^ 2 * A ^ 2 := by
  obtain ⟨C, hC⟩ := rvsTruncScale_deriv
  refine ⟨|C|, abs_nonneg C, fun s A hA c c' σ σ' hσ hσ' r r' y => ?_⟩
  have hA0 : 0 ≤ A := by linarith
  have hKA : ∀ k, k ≤ 3 → ∀ x, ‖iteratedDeriv k (rvsTruncGA A) x‖ ≤ |C| * A := by
    intro k hk x
    rw [Real.norm_eq_abs]
    exact (hC A hA k hk x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hA0)
  -- the coordinate functionals
  set L₁ : (Fin s → ℝ) →L[ℝ] ℝ :=
    σ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) r) with hL₁def
  set L₂ : (Fin s → ℝ) →L[ℝ] ℝ :=
    σ' • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) r') with hL₂def
  have hproj : ∀ (ρ : ℝ) (j : Fin s), |ρ| ≤ 1 →
      ‖ρ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) j : (Fin s → ℝ) →L[ℝ] ℝ)‖
        ≤ 1 := by
    intro ρ j hρ
    have hp : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) j :
        (Fin s → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        simpa using norm_le_pi_norm x j)
    refine (norm_smul_le ρ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) j :
        (Fin s → ℝ) →L[ℝ] ℝ)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_one₀ hρ (norm_nonneg _) hp
  have hL1 : ‖L₁‖ ≤ 1 := hproj σ r hσ
  have hL2 : ‖L₂‖ ≤ 1 := hproj σ' r' hσ'
  set F₁ : ℝ → ℝ := fun t => rvsTruncGA A (c - t) with hF₁
  set F₂ : ℝ → ℝ := fun t => rvsTruncGA A (c' - t) with hF₂
  have hF₁c : ContDiff ℝ 3 F₁ :=
    ((rvsTruncGA_contDiff A).comp (contDiff_const.sub contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
  have hF₂c : ContDiff ℝ 3 F₂ :=
    ((rvsTruncGA_contDiff A).comp (contDiff_const.sub contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
  have hsingle : ∀ i, i ≤ 3 → ∀ z : Fin s → ℝ, ‖iteratedFDeriv ℝ i (F₁ ∘ L₁) z‖ ≤ |C| * A :=
    fun i hi z => rvsTruncProj_norm_le F₁ hF₁c L₁ hL1 (|C| * A)
      (fun k hk t => rvsTruncReflect_iter_norm A c (|C| * A) (hKA) k hk t) i hi z
  have hsingle' : ∀ i, i ≤ 3 → ∀ z : Fin s → ℝ, ‖iteratedFDeriv ℝ i (F₂ ∘ L₂) z‖ ≤ |C| * A :=
    fun i hi z => rvsTruncProj_norm_le F₂ hF₂c L₂ hL2 (|C| * A)
      (fun k hk t => rvsTruncReflect_iter_norm A c' (|C| * A) (hKA) k hk t) i hi z
  have hfun₁ : (fun y : Fin s → ℝ => rvsTruncGA A (c - σ * y r)) = F₁ ∘ L₁ := by
    funext z
    simp [hF₁, hL₁def]
  have hfun₂ : (fun y : Fin s → ℝ => rvsTruncGA A (c' - σ' * y r')) = F₂ ∘ L₂ := by
    funext z
    simp [hF₂, hL₂def]
  have hc₁ : ContDiff ℝ 3 (fun y : Fin s → ℝ => rvsTruncGA A (c - σ * y r)) := by
    rw [hfun₁]
    exact hF₁c.comp L₁.contDiff
  have hc₂ : ContDiff ℝ 3 (fun y : Fin s → ℝ => rvsTruncGA A (c' - σ' * y r')) := by
    rw [hfun₂]
    exact hF₂c.comp L₂.contDiff
  have hprod_c : ContDiff ℝ 3 (fun y : Fin s → ℝ =>
      rvsTruncGA A (c - σ * y r) * rvsTruncGA A (c' - σ' * y r')) := hc₁.mul hc₂
  have hbd : ∀ z : Fin s → ℝ, |rvsTruncGA A (c - σ * z r) * rvsTruncGA A (c' - σ' * z r')|
      ≤ 4 * A ^ 2 := by
    intro z
    have h1 := rvsTruncGA_nonneg hA (c - σ * z r)
    have h2 := rvsTruncGA_le_two hA (c - σ * z r)
    have h3 := rvsTruncGA_nonneg hA (c' - σ' * z r')
    have h4 := rvsTruncGA_le_two hA (c' - σ' * z r')
    rw [abs_of_nonneg (mul_nonneg h1 h3)]
    nlinarith
  refine ⟨?_, hprod_c, hbd y, ?_⟩
  · rw [hfun₁]
    exact hsingle 3 le_rfl y
  · have hcf₁ : ContDiff ℝ 3 (F₁ ∘ L₁) := hfun₁ ▸ hc₁
    have hcf₂ : ContDiff ℝ 3 (F₂ ∘ L₂) := hfun₂ ▸ hc₂
    have hprodeq : (fun y : Fin s → ℝ => rvsTruncGA A (c - σ * y r) * rvsTruncGA A (c' - σ' * y r'))
        = fun y => (F₁ ∘ L₁) y * (F₂ ∘ L₂) y := by
      rw [← hfun₁, ← hfun₂]
    rw [hprodeq]
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hcf₁ hcf₂ y (n := 3) (by exact_mod_cast le_refl 3)
    refine hmul.trans ?_
    calc ∑ i ∈ Finset.range (3 + 1), (Nat.choose 3 i : ℝ) * ‖iteratedFDeriv ℝ i (F₁ ∘ L₁) y‖
          * ‖iteratedFDeriv ℝ (3 - i) (F₂ ∘ L₂) y‖
        ≤ ∑ i ∈ Finset.range (3 + 1), (Nat.choose 3 i : ℝ) * (|C| * A) * (|C| * A) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi4 : i < 3 + 1 := Finset.mem_range.1 hi
          have hi3 : i ≤ 3 := by omega
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hsingle i hi3 y) (Nat.cast_nonneg _))
            (hsingle' (3 - i) (by omega) y) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg C) hA0))
      _ = 8 * |C| ^ 2 * A ^ 2 := by
          norm_num [Finset.sum_range_succ, Nat.choose]
          linear_combination (8 * A ^ 2) * sq_abs C

end RieszChaos.ProofsB
