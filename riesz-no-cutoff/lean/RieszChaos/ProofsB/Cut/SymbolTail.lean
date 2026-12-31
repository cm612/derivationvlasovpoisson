module

public import RieszChaos.ProofsB.Cut.SymbolTelescope
public import RieszChaos.ProofsB.M3.SymCutoff
public import RieszChaos.ProofsB.M3.SymProject

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_symbol_tail_point {T : ℝ} {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖a s z - mthree_truncated_symbol χ ((N:ℝ)^τ) a s z‖ ≤
        M * (N:ℝ)^(-A) * japaneseBracket z ^ k := by
  obtain ⟨k,M,hM,hb⟩ := ha.bound 0
  obtain ⟨l,hl⟩ := exists_nat_gt (A/τ)
  refine ⟨k+l,M,hM,?_⟩
  intro N hn s hs z
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hj := japaneseBracket_pos z
  let R := (N:ℝ)^τ
  have hR : 0 < R := by unfold R; positivity
  by_cases hz : phaseNorm z ≤ R
  · rw [mthree_truncated_symbol_one hχ hR s hz,sub_self,norm_zero]
    positivity
  have hJ : R ≤ japaneseBracket z := by
    refine (lt_of_not_ge hz).le.trans ?_
    unfold phaseNorm japaneseBracket
    exact Real.sqrt_le_sqrt (by linarith)
  have hpow : 1 ≤ (N:ℝ)^(-A) * japaneseBracket z ^ l := by
    have hl' : A ≤ τ * (l:ℝ) := by linarith [(div_lt_iff₀ hτ).mp hl]
    calc
      _ = (N:ℝ)^(-A) * (N:ℝ)^A := by rw [← Real.rpow_add hp,neg_add_cancel,Real.rpow_zero]
      _ ≤ (N:ℝ)^(-A) * (N:ℝ)^(τ*(l:ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' hl') (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_mul_natCast hp.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hJ l) (by positivity)
  have h := hb s hs z
  rw [norm_iteratedFDeriv_zero] at h
  have hc : 0 ≤ (2 + phaseNormSq (R⁻¹ • z))/3 := by linarith [phaseNormSq_nonneg (R⁻¹ • z)]
  have h₀ : 0 ≤ mthree_symbol_cutoff χ R z := hχ.nonneg hc
  have h₁ : mthree_symbol_cutoff χ R z ≤ 1 := hχ.le_one hc
  calc
    _ = (1 - mthree_symbol_cutoff χ R z) * ‖a s z‖ := by
      change ‖a s z - mthree_symbol_cutoff χ R z • a s z‖ = _
      rw [show a s z - mthree_symbol_cutoff χ R z • a s z =
        (1 - mthree_symbol_cutoff χ R z) • a s z by rw [sub_smul,one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    _ ≤ M * japaneseBracket z ^ k := (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ h₀)).trans h
    _ ≤ (M * japaneseBracket z ^ k) * ((N:ℝ)^(-A) * japaneseBracket z ^ l) :=
      le_mul_of_one_le_right (by positivity) hpow
    _ = _ := by rw [pow_add]; ring

theorem cut_symbol_shell_supremum {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {z : ℝ} (hz : z ∈ cut_coul_midpoint_window) {N : ℕ} (hn : 1 ≤ N) (y : Pos) :
    ‖shellRieszKernel 2 χ ((expScalesCoulomb z).r N) y‖ ≤ 5 * (N:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  let R := (N:ℝ)^(-z)
  have hR : 0 < R := by unfold R; positivity
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hB : R ^ (-(2:ℝ)) ≤ (N:ℝ)^2 := by
    have h := hz.2
    unfold R
    rw [← Real.rpow_mul hp.le,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change ‖shellRieszKernel 2 χ R y‖ ≤ _
  rw [msh_shellRieszKernel_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (pr_regKernel_bound hα hχ (show 0 < R/2 by positivity) y)
    (pr_regKernel_bound hα hχ hR y)).trans ?_)
  rw [Real.div_rpow hR.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two]
  rw [div_inv_eq_mul]
  linarith

end RieszChaos.ProofsB
