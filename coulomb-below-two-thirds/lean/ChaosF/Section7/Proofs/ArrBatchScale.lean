module

public import ChaosF.Section4.Proofs.TubeSelection
public import ChaosF.Section3.Proofs.SparseCells

/-! # Batch thresholds for ball and tube counts -/

@[expose] public section

namespace ChaosF.Proofs

private theorem arr_batch_entropy (N g : ℕ) (hN : 2 ≤ N) :
    (N:ℝ)^g + 1 ≤ Real.exp ((g+1:ℝ)*logScale N) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hn₁ : (1:ℝ) ≤ N := by linarith
  have hpow : (1:ℝ) ≤ (N:ℝ)^g := one_le_pow₀ hn₁
  have hl : Real.log (N:ℝ) ≤ logScale N := Real.log_le_log hp (by linarith : (N:ℝ) ≤ 2*N)
  calc
    _ ≤ 2*(N:ℝ)^g := by linarith
    _ = Real.exp (Real.log 2 + (g:ℝ)*Real.log (N:ℝ)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num),Real.exp_natCast_mul,Real.exp_log hp]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h2 := Real.log_two_lt_d9
      have hL := st_logScale_one hN
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg g)]

theorem arr_batch_scale (a C : ℝ) (ha : 0<a) (hC : 0<C) (n g : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N → ∀ F : ℝ, 1 ≤ F →
      ∃ m k : ℕ, 1≤m ∧ 1≤k ∧ (k:ℝ) ≤ B*logScale N^(n+1)*F ∧
        (((m-1)*k:ℕ):ℝ) ≤ B*logScale N^(n+1)*likelihoodScale N ∧
        ((N:ℝ)^g+1)^m * ((C*logScale N^n*m*F)^(m*k) / ((m*k).factorial:ℝ)) ≤
          Real.exp (-a*likelihoodScale N) := by
  let A := 1+a+2*g+C*Real.exp 3
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A+1,by positivity,2,?_⟩
  intro N _ hN F hF
  let l := logScale N
  let p := likelihoodScale N
  let m := ⌈p/F⌉₊
  let k := ⌈A*l^(n+1)*F⌉₊
  have hl : 1 ≤ l := st_logScale_one hN
  have hp : 1 ≤ p := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hmp : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
  have hkp : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by positivity)
  have hm : (m:ℝ)*F ≥ p := (div_le_iff₀ hF₀).mp (Nat.le_ceil _)
  have hm' : ((m-1:ℕ):ℝ)*F ≤ p := by
    rw [Nat.cast_sub hmp,Nat.cast_one]
    apply (le_div_iff₀ hF₀).mp
    linarith [Nat.ceil_lt_add_one (show 0 ≤ p/F by positivity)]
  have hk : A*l^(n+1)*F ≤ (k:ℝ) := Nat.le_ceil _
  have hbase : 1 ≤ l^(n+1)*F :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hF
  have hk' : (k:ℝ) ≤ (A+1)*l^(n+1)*F := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ A*l^(n+1)*F by positivity)
    linarith only [hh,hbase,show (A+1)*l^(n+1)*F = A*l^(n+1)*F + l^(n+1)*F by ring]
  refine ⟨m,k,hmp,hkp,hk',?_,?_⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ ((m-1:ℕ):ℝ)*((A+1)*l^(n+1)*F) := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _)
      _ = (A+1)*l^(n+1)*(((m-1:ℕ):ℝ)*F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  · have hm₀ : 0 < m := hmp
    have hk₀ : 0 < k := hkp
    have hAl : C*Real.exp 3 ≤ A := by
      dsimp [A]
      linarith [Nat.cast_nonneg (α := ℝ) g]
    have hLg : (g+1:ℝ) ≤ A := by
      dsimp [A]
      linarith [show 0 ≤ C*Real.exp 3 by positivity,Nat.cast_nonneg (α := ℝ) g]
    have hal : a ≤ A := by
      dsimp [A]
      linarith [Nat.cast_nonneg (α := ℝ) g,show 0 ≤ C*Real.exp 3 by positivity]
    have hpow : l^n ≤ l^(n+1) := pow_le_pow_right₀ hl (by omega)
    have hpow' : l ≤ l^(n+1) := by simpa only [pow_one] using
      (pow_le_pow_right₀ hl (show 1 ≤ n+1 by omega))
    have hsmall : (C*l^n*m*F)*Real.exp (2+1) ≤ ((m*k:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      calc
        _ = (m:ℝ)*((C*Real.exp 3)*l^n*F) := by norm_num <;> ring
        _ ≤ (m:ℝ)*(A*l^(n+1)*F) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
    have hfact := tube_factorial_exponential (C*l^n*m*F) 2 (by positivity)
      (m*k) (Nat.mul_pos hm₀ hk₀) hsmall
    have hkL : (g+1:ℝ)*l ≤ k := calc
      _ ≤ A*l := mul_le_mul_of_nonneg_right hLg (by positivity)
      _ ≤ A*l^(n+1)*F := by
        calc _ ≤ A*l^(n+1) := mul_le_mul_of_nonneg_left hpow' hA.le
             _ ≤ _ := le_mul_of_one_le_right (by positivity) hF
      _ ≤ _ := hk
    have hka : a*F ≤ k := calc
      _ ≤ A*F := mul_le_mul_of_nonneg_right hal hF₀.le
      _ ≤ A*l^(n+1)*F := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hA.le (one_le_pow₀ hl)) hF₀.le
      _ ≤ _ := hk
    have hpay : a*p ≤ ((m*k:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      calc
        _ ≤ a*((m:ℝ)*F) := mul_le_mul_of_nonneg_left hm ha.le
        _ = (m:ℝ)*(a*F) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hka (Nat.cast_nonneg _)
    have hcard : ((N:ℝ)^g+1)^m ≤ Real.exp ((m*k:ℕ):ℝ) := by
      calc
        _ ≤ (Real.exp ((g+1:ℝ)*l))^m := pow_le_pow_left₀ (by positivity) (arr_batch_entropy N g hN) _
        _ = Real.exp ((m:ℝ)*((g+1:ℝ)*l)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ _ := by
          rw [Real.exp_le_exp,Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left hkL (Nat.cast_nonneg _)
    calc
      _ ≤ Real.exp ((m*k:ℕ):ℝ) * Real.exp (-2*((m*k:ℕ):ℝ)) :=
        mul_le_mul hcard hfact (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (-((m*k:ℕ):ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end ChaosF.Proofs
