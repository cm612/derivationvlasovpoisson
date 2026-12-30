module

public import RieszChaos.ProofsB.SoftReverse.RvsGauHp
public import RieszChaos.ProofsB.SoftReverse.RvsGauCplxN

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- `|log(1+y) - (y - y²/2)| ≤ 2|y|³` for `|y| ≤ 1/2`. -/
lemma rvs_log_two (y : ℝ) (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2)| ≤ 2 * |y| ^ 3 := by
  have hlt : |-y| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  have hE : |-y| ^ (2 + 1) / (1 - |-y|) ≤ 2 * |y| ^ 3 := by
    rw [abs_neg, div_le_iff₀ (by linarith)]
    have h3 : 0 ≤ |y| ^ 3 := by positivity
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ 1 - 2 * |y|)]
  have h2 := le_trans h hE
  norm_num [Finset.sum_range_succ] at h2
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

/-- `rexp (c * log ∏ xᵢ) = ∏ xᵢ ^ c` for positive `xᵢ`. -/
lemma rvs_exp_mul_log_prod {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    rexp (c * Real.log (∏ i, x i)) = ∏ i, x i ^ c := by
  rw [Real.log_prod (fun i _ => (hx i).ne'), Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hx i)]
  congr 1
  ring

/-- The rvsM formula in an eigenbasis. -/
lemma rvs_M_eig {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i) :
    rvsM h = 1 / 2 * ∑ i, (lam i - Real.log (1 + lam i)) := by
  have hT : ∀ i, h.toLinearMap (b i) = lam i • b i := fun i => hb i
  have hS : ∀ i, ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap) (b i) = (1 + lam i) • b i := by
    intro i
    simp [hb, add_smul]
  have hdet : LinearMap.det ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap) = ∏ i, (1 + lam i) :=
    rvs_det_diag b _ (fun i => 1 + lam i) hS
  have htr : LinearMap.trace ℝ (RvsV m) h.toLinearMap = ∑ i, lam i :=
    rvs_trace_diag b h.toLinearMap lam hT
  unfold rvsM
  rw [hdet, htr, Real.log_prod (fun i _ => (by linarith [hl i] : (1 + lam i) ≠ 0)),
    Finset.sum_sub_distrib]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

/-- `|rvsM h - (Σ λᵢ²)/4| ≤ Σ |λᵢ|³` in an eigenbasis with `|λᵢ| ≤ 1/2`. -/
lemma rvs_M_approx {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i) (hlam : ∀ i, |lam i| ≤ 1 / 2) :
    |rvsM h - (∑ i, lam i ^ 2) / 4| ≤ ∑ i, |lam i| ^ 3 := by
  rw [rvs_M_eig h b lam hb hl]
  have e : 1 / 2 * ∑ i, (lam i - Real.log (1 + lam i)) - (∑ i, lam i ^ 2) / 4
      = ∑ i, (-(1 / 2)) * (Real.log (1 + lam i) - (lam i - lam i ^ 2 / 2)) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := rvs_log_two (lam i) (hlam i)
  linarith

/-- Elementary bound: `(1+λ)^(1/4) (1+λ/2)^(-1/2) ≤ exp(-λ²/200)` for `|λ| ≤ 1/8`. -/
lemma rvs_sqrt_factor (lam : ℝ) (hlam : |lam| ≤ 1 / 8) :
    (1 + lam) ^ (1 / 4 : ℝ) * (1 + 1 / 2 * lam) ^ (-(1 / 2) : ℝ) ≤ rexp (-(lam ^ 2 / 200)) := by
  have hab := abs_le.mp hlam
  have hp1 : 0 < 1 + lam := by linarith [hab.1]
  have hp2 : 0 < 1 + 1 / 2 * lam := by linarith [hab.1]
  rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hU := rvs_log_upper lam (le_trans hlam (by norm_num))
  have hL := rvs_log_two (1 / 2 * lam) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_le.mpr hab])
  have hcube : |lam| ^ 3 ≤ lam ^ 2 / 8 := by
    have : |lam| ^ 3 = |lam| * lam ^ 2 := by rw [← sq_abs lam]; ring
    rw [this]
    nlinarith [sq_nonneg lam, abs_nonneg lam]
  have habs : |1 / 2 * lam| ^ 3 = |lam| ^ 3 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  rw [habs] at hL
  have hL' := (abs_le.mp hL).1
  nlinarith [sq_nonneg lam, hcube, hU, hL']

/-- Integrand identity: `exp(-(rvsM h + rvsQuad h y)/2)` in an eigenbasis. -/
lemma rvs_sqrt_integrand {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i) (y : RvsV m) :
    rexp (-(rvsM h + rvsQuad h y) / 2)
      = (∏ i, (1 + lam i) ^ (1 / 4 : ℝ)) * rexp (-(1 / 2) * ⟪y, ((1 / 2 : ℝ) • h) y⟫) := by
  have hpos : ∀ i, 0 < 1 + lam i := fun i => by linarith [hl i]
  have hS : ∀ i, ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap) (b i) = (1 + lam i) • b i := by
    intro i
    simp [hb, add_smul]
  have hdet : LinearMap.det ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap) = ∏ i, (1 + lam i) :=
    rvs_det_diag b _ (fun i => 1 + lam i) hS
  have e4 : ((1 / 2 : ℝ) • h) y = (1 / 2 : ℝ) • h y := by simp
  rw [← rvs_exp_mul_log_prod (1 / 4) (fun i => 1 + lam i) hpos, ← hdet, ← Real.exp_add]
  congr 1
  unfold rvsM rvsQuad
  rw [e4, real_inner_smul_right]
  ring

end RieszChaos.ProofsB
