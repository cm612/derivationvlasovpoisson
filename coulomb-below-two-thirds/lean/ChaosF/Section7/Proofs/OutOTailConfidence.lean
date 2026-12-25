module

public import ChaosF.Section7.Proofs.OutOTailFarScale

/-! # Confidence and deviation size for the averaged cutoff difference -/

@[expose] public section
namespace ChaosF.Proofs

open S7

private lemma out_o_confidence_scales {N : ℕ} (hn : 0 < (N : ℝ)) (L : Restart N)
    (ho : L.Outer) :
    likelihoodScale N = (N : ℝ)^(0.100315 : ℝ) ∧
    charge N * L.I.h * out_o_far N = (N : ℝ)^(-1.279583 : ℝ) ∧
    L.sq / scLam N = (N : ℝ)^(-0.7185505 : ℝ) := by
  have hqh : charge N * L.I.h = (N : ℝ)^(-1.219583 : ℝ) := by
    rw [charge, ho.1, sch1, powScale, ← Real.rpow_neg_one, ← Real.rpow_add hn]
    congr 1
    norm_num [eta]
  refine ⟨?_, ?_, ?_⟩
  · unfold likelihoodScale
    congr 1
    norm_num [eta]
  · rw [hqh, out_o_far, ← Real.rpow_add hn]
    congr 1
    norm_num
  · unfold Restart.sq scLam powScale
    rw [hqh, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
    congr 1
    norm_num [eta]

theorem out_o_tail_confidence (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ L : Restart N, L.Outer →
      let t := (a+2)*likelihoodScale N
      let B := C*charge N*L.I.h*out_o_far N
      1 ≤ t ∧ 2*Real.exp (-t) ≤ Real.exp (-(a*likelihoodScale N)) ∧
        16*(Real.sqrt (t*(N*B^2)) + t*B) ≤ L.sq/scLam N := by
  let K := 16*(C*Real.sqrt (a+2)+C*(a+2))
  obtain ⟨n, hn⟩ := pth_log_small K 0.010875 0 (by norm_num)
  refine ⟨max 2 n, ?_⟩
  intro N hN L ho t B
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨hp, hq, hs⟩ := out_o_confidence_scales hn₀ L ho
  have hp₁ : 1 ≤ likelihoodScale N := by rw [hp]; exact Real.one_le_rpow hn₁ (by norm_num)
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) hp₁, ?_, ?_⟩
  · have hexp : 2 ≤ Real.exp (2*likelihoodScale N) :=
      (show (2:ℝ) ≤ 2*likelihoodScale N+1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (2*likelihoodScale N)*Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hB : B = C*(N : ℝ)^(-1.279583 : ℝ) := by
    dsimp [B]
    rw [mul_assoc C, mul_assoc C, hq]
  have hlin : t*B = (C*(a+2))*(N : ℝ)^(-1.179268 : ℝ) := by
    dsimp [t]
    rw [hB,hp]
    calc
      _ = (C*(a+2))*((N : ℝ)^(0.100315 : ℝ)*(N : ℝ)^(-1.279583 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
  have hvar : t*((N : ℝ)*B^2) = (C^2*(a+2))*(N : ℝ)^(-1.458851 : ℝ) := by
    have hB₂ : B^2 = C^2*(N : ℝ)^(-2.559166 : ℝ) := by
      rw [hB, mul_pow, ← Real.rpow_mul_natCast hn₀.le]
      congr 1
      norm_num
    dsimp [t]
    rw [hp,hB₂]
    calc
      _ = (C^2*(a+2))*(((N : ℝ)^(0.100315 : ℝ)*(N : ℝ)^(1 : ℝ))*(N : ℝ)^(-2.559166 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
  have hstd : Real.sqrt (t*((N : ℝ)*B^2)) = (C*Real.sqrt (a+2))*(N : ℝ)^(-0.7294255 : ℝ) := by
    rw [hvar, Real.sqrt_mul (by positivity : 0 ≤ C^2*(a+2)),
      Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le,
      Real.sqrt_eq_rpow ((N : ℝ)^(-1.458851 : ℝ)), ← Real.rpow_mul hn₀.le]
    congr 1
    norm_num
  have hlin' : t*B ≤ (C*(a+2))*(N : ℝ)^(-0.7294255 : ℝ) := by
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by positivity)
  have hK : K ≤ (N : ℝ)^(0.010875 : ℝ) := by
    have h := hn N (by omega)
    simp only [pow_zero, mul_one] at h
    have hpos := Real.rpow_pos_of_pos hn₀ (0.010875 : ℝ)
    linarith only [(div_le_iff₀ hpos).1 h, hpos]
  calc
    _ ≤ 16*((C*Real.sqrt (a+2))*(N : ℝ)^(-0.7294255 : ℝ) +
        (C*(a+2))*(N : ℝ)^(-0.7294255 : ℝ)) := by
      rw [hstd]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hlin') (by norm_num)
    _ = K*(N : ℝ)^(-0.7294255 : ℝ) := by dsimp [K]; ring
    _ ≤ (N : ℝ)^(0.010875 : ℝ)*(N : ℝ)^(-0.7294255 : ℝ) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hn₀.le _)
    _ = _ := by rw [hs, ← Real.rpow_add hn₀]; norm_num

end ChaosF.Proofs
