module

public import ChaosF.Section7.Proofs.OutOMatDev
public import ChaosF.Section7.Proofs.MatrixMasterConstants
public import ChaosF.Section7.Proofs.TasmMore

/-! # One logarithmic bound for the step list and all outer test prices -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem out_o_mat_log (Cf Cl Ct C : ℝ) (ml mt m : ℕ) (hC : 0 < C) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ L : Restart N, L.Outer →
      Cf*L.I.h ≤ 1/16 ∧ Cf*L.I.h^2 ≤ 1/16 ∧
      ∃ J : ℝ, 1 ≤ J ∧ J ≤ 5*J^3 ∧ logScale N ≤ J ∧
        Cl*logScale N^ml ≤ J ∧ Ct*logScale N^mt ≤ J ∧ C*logScale N^m ≤ J ∧
        1000000*(5*J^3)^10*tiny L eta ≤ tiny L (eta/2) := by
  let D := 1+|Cl|+|Ct|+C
  let k := 1+ml+mt+m
  have hD : 1 ≤ D := by unfold D; linarith [abs_nonneg Cl,abs_nonneg Ct]
  have hD₀ := zero_lt_one.trans_le hD
  obtain ⟨n,hlog⟩ := tasm_log_le (1000000*(5*D^3)^10) (by positivity) (k*3*10) (eta/2)
    (by norm_num [eta])
  obtain ⟨n',hscale⟩ := tasm_pow_le (16*max 0 Cf) (-219583) 0 (by norm_num)
  refine ⟨n+n'+2,?_⟩
  intro N hn L ho
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh : 0 < L.I.h := by rw [ho.1]; exact Real.rpow_pos_of_pos hn₀ _
  have hh₁ : L.I.h ≤ 1 := by
    rw [ho.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta,sch1,powScale])
  have hm : max 0 Cf * L.I.h ≤ 1/16 := by
    have he := hscale N (by omega)
    rw [ho.1]
    change 16*max 0 Cf*sch1 N ≤ powScale 0 N at he
    rw [show powScale 0 N = 1 by simp [powScale]] at he
    linarith only [he]
  have ht : 1 ≤ logScale N := st_logScale_one (by omega)
  let J := D * logScale N^k
  have hj : logScale N ≤ J := by
    simpa only [one_mul,pow_one] using matrix_poly_bound 1 D _ 1 k hD hD₀.le ht (by unfold k; omega)
  have hJ := ht.trans hj
  have hJ' : J ≤ J^3 := by simpa using pow_le_pow_right₀ hJ (by decide : 1 ≤ 3)
  have hc : C ≤ D := by unfold D; linarith [abs_nonneg Cl,abs_nonneg Ct]
  have hcl : Cl ≤ D := by unfold D; linarith [le_abs_self Cl,abs_nonneg Ct]
  have hct : Ct ≤ D := by unfold D; linarith [le_abs_self Ct,abs_nonneg Cl]
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le).trans hm,
    (mul_le_mul (le_max_right _ _) (pow_le_of_le_one hh.le hh₁ (by decide : (2:ℕ) ≠ 0))
      (sq_nonneg _) (le_max_left _ _)).trans hm, J,hJ,by linarith,hj,
    matrix_poly_bound _ _ _ _ _ hcl hD₀.le ht (by unfold k; omega),
    matrix_poly_bound _ _ _ _ _ hct hD₀.le ht (by unfold k; omega),
    matrix_poly_bound _ _ _ _ _ hc hD₀.le ht (by unfold k; omega),?_⟩
  have hK : 1000000*(5*J^3)^10 ≤ (N:ℝ)^(eta/2) := by
    refine le_trans (le_of_eq ?_) (hlog N (by omega))
    unfold J
    rw [pow_mul,pow_mul,mul_pow D,← mul_assoc (5:ℝ),mul_pow,← mul_assoc]
  have hP : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn₀.le _
  have hT : 0 ≤ tiny L eta := by unfold tiny; positivity
  refine (mul_le_mul_of_nonneg_right hK hT).trans_eq ?_
  unfold tiny
  rw [← mul_assoc,← Real.rpow_add hn₀,show eta/2 + -eta = -(eta/2) by ring]

end ChaosF.Proofs
