module

public import RieszChaos.Information.FixedDefs

/-! # Choosing the dyadic block used by the posterior estimate -/

@[expose] public section
namespace RieszChaos

/-- Rounding the desired scale down to a dyadic number loses at most
`log 2` in the logarithmic information exponent. -/
theorem infoGram_dyadic_block (x : ℝ) (hx : Real.log 2 ≤ x) :
    ∃ j : ℕ, 1 ≤ j ∧ Real.log ((2^j:ℕ):ℝ) ≤ x ∧
      x-Real.log 2 ≤ Real.log ((2^j:ℕ):ℝ) := by
  let n := ⌊Real.exp x⌋₊
  let j := Nat.log 2 n
  have hn : 2 ≤ n := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat,← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr hx
  have hp : 2^j ≤ n := Nat.pow_log_le_self _ (by omega)
  have hq : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hj : 1 ≤ j := by
    by_contra H
    have h0 : j = 0 := by omega
    simp [h0] at hq
    omega
  have he : (((2^j:ℕ):ℝ)) ≤ Real.exp x :=
    (by exact_mod_cast hp : ((2^j:ℕ):ℝ) ≤ n).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlt : Real.exp x < (((2^(j+1):ℕ):ℝ)) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show n+1 ≤ 2^(j+1) from hq))
  have hm : 0 < ((2^j:ℕ):ℝ) := by positivity
  refine ⟨j,hj,?_ ,?_⟩
  · exact (Real.log_le_log hm he).trans_eq (Real.log_exp _)
  · have h := Real.log_lt_log (Real.exp_pos x) hlt
    rw [Real.log_exp,Nat.cast_pow,pow_succ,Real.log_mul (by positivity) (by norm_num)] at h
    norm_num at h
    push_cast
    rw [Real.log_pow]
    linarith

/-- Common finite- and infinite-regularity posterior parameter-width test:
only the product of the mesh exponent and the width exponent is relevant. -/
theorem infoGram_posterior_width {N m : ℕ} {d : ℝ}
    (hN : 1 ≤ N) (hm : 2 ≤ m) (hd : 0 ≤ d)
    (h : d*Real.log m ≤ Real.log N/100) :
    (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-d) := by
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Real.rpow_def_of_pos hNp,Real.rpow_def_of_pos hmp]
  apply Real.exp_le_exp.mpr
  linarith

/-- When the mesh is (masymp\exp(ε L_N)), the logarithmic loss in the
infinite-regularity width fits the same posterior condition. -/
theorem infoGram_posterior_width_infinite {N j : ℕ} {ε D : ℝ}
    (hN : 1 ≤ N) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hlog : 1 ≤ Real.log (2+Real.log N)) (hj : (j:ℝ) ≤ Real.log N)
    (hm : Real.log ((2^j:ℕ):ℝ) ≤ ε*fixedLN N)
    (hεD : ε*(D+1) ≤ 1/100) (hj1 : 1 ≤ j) :
    (N:ℝ)^(-(1:ℝ)/100) ≤ ((2^j:ℕ):ℝ)^(-(D+Real.log (2+(j:ℝ)))) := by
  have hln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hξ : 0 ≤ Real.log (2+(j:ℝ)) := Real.log_nonneg (by linarith [(show 0 ≤ (j:ℝ) from Nat.cast_nonneg j)])
  apply infoGram_posterior_width hN
    (show 2 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0 < 2) hj1)
    (by positivity)
  let Λ := Real.log (2+Real.log N)
  have hΛ : 0 < Λ := by change 1 ≤ Λ at hlog; linarith
  have hjΛ : Real.log (2+(j:ℝ)) ≤ Λ := Real.log_le_log (by positivity) (by linarith)
  have hm0 : 0 ≤ Real.log ((2^j:ℕ):ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0 < 2))
  have hDL : D+Real.log (2+(j:ℝ)) ≤ (D+1)*Λ := by
    change 1 ≤ Λ at hlog
    nlinarith [mul_le_mul_of_nonneg_left hlog hD]
  have hLN : fixedLN N = Real.log N/Λ := rfl
  calc
    _ ≤ ((D+1)*Λ)*(ε*fixedLN N) := mul_le_mul hDL hm hm0 (by positivity)
    _ = (ε*(D+1))*Real.log N := by rw [hLN]; field_simp <;> ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hεD hln]

end RieszChaos
