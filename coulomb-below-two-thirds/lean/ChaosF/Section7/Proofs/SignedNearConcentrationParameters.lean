module
public import ChaosF.Section7.Proofs.SignedCatalogueEntropy

@[expose] public section
namespace ChaosF.S7

/-- Choose the trimming and concentration parameters before any
survivor or receiver-cut selection. Besides their entropy lower
bounds they stay polynomial in the logarithmic scale. -/
theorem signed_near_concentration_parameters
    (a K U : ℝ) (ha : 0  ≤  a) (hK : 0  ≤  K) (hU : 0  ≤  U) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P L Λ H₁ H₂ J : ℝ,
      1  ≤  P → 1  ≤  L → 0  ≤  Λ → Λ  ≤  U*L^m → 0  ≤  J → J  ≤  K*L^2 →
      0  ≤  H₁ → H₁  ≤  K*L → 0  ≤  H₂ → H₂  ≤  K*L →
      ∃ pc ps n : ℕ, ∃ t : ℝ,
        0 < pc ∧ P  ≤  pc ∧ Λ*P  ≤  ps ∧ 1  ≤  n ∧ 0 < t ∧
        a*P+Real.log (1+J)+(pc:ℝ)*(1+H₁)  ≤  n ∧
        a*P+(ps:ℝ)*(1+H₂)+J*((pc:ℝ)*(1+H₁))+Real.log 3+4*L  ≤  t ∧
        (n:ℝ)  ≤  C*P*L^(m+4) ∧ t  ≤  C*P*L^(m+4) := by
  let C := 1+a+K+2*(1+K)+(U+1)*(1+K)+2*K*(1+K)+Real.log 3+4
  have hlog₃ : 0  ≤  Real.log 3 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro P L Λ H₁ H₂ J hP hL hΛ hΛU hJ hJK hH₁ hH₁K hH₂ hH₂K
  let pc := ⌈P⌉₊
  let ps := ⌈Λ*P⌉₊
  let n₀ := a*P+Real.log (1+J)+(pc:ℝ)*(1+H₁)
  let n := ⌈n₀⌉₊
  let t := a*P+(ps:ℝ)*(1+H₂)+J*((pc:ℝ)*(1+H₁))+Real.log 3+4*L
  have hP₀ : 0<P := by linarith
  have hL₀ : 0<L := by linarith
  have hpc : P ≤ pc := Nat.le_ceil _
  have hpc' : (pc:ℝ) ≤ 2*P := by
    exact (Nat.ceil_lt_add_one hP₀.le).le.trans (by linarith)
  have hps : Λ*P ≤ ps := Nat.le_ceil _
  have hps' : (ps:ℝ)  ≤  (U+1)*P*L^m := by
    refine (Nat.ceil_lt_add_one (mul_nonneg hΛ hP₀.le)).le.trans ?_
    have hΛ' := mul_le_mul_of_nonneg_right hΛU hP₀.le
    have hpow : 1 ≤ L^m := one_le_pow₀ hL
    nlinarith [mul_le_mul hP hpow (by norm_num : (0:ℝ) ≤ 1) hP₀.le]
  have hJlog : 0 ≤ Real.log (1+J) := Real.log_nonneg (by linarith)
  have hlogJ' : Real.log (1+J) ≤ K*L^2 := by
    refine le_trans ?_ hJK
    have h := Real.log_le_sub_one_of_pos (show 0<1+J by linarith)
    linarith
  have hH₁' : 0 ≤ 1+H₁ := by linarith
  have hH₁B : 1+H₁ ≤ (1+K)*L := by nlinarith
  have hH₂B : 1+H₂ ≤ (1+K)*L := by nlinarith
  have hn₀ : 1 ≤ n₀ := by
    have hP' : (1:ℝ) ≤ pc := hP.trans hpc
    have hz := mul_le_mul hP' (show 1 ≤ 1+H₁ by linarith) (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    unfold n₀
    linarith [mul_nonneg ha hP₀.le]
  have hnp : 1 ≤ n := by
    have hn' : (1:ℝ) ≤ n := hn₀.trans (Nat.le_ceil _)
    exact_mod_cast hn'
  refine ⟨pc,ps,n,t,(by have h : (0:ℝ)<pc := hP₀.trans_le hpc; exact_mod_cast h),
    hpc,hps,hnp,by unfold t; positivity,Nat.le_ceil _,le_rfl,?_⟩
  let B := P*L^(m+4)
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have hB (j : ℕ) (hj : j ≤ m+4) : P*L^j ≤ B :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hj) hP₀.le
  have hB₁ : 1 ≤ B := by
    unfold B
    exact (mul_le_mul hP (one_le_pow₀ hL) (by norm_num : (0:ℝ) ≤ 1) hP₀.le).trans_eq' (by ring)
  have hBP : P ≤ B := by simpa using hB 0 (by omega)
  have hAP := mul_le_mul_of_nonneg_left hBP ha
  have hlogTerm : Real.log (1+J) ≤ K*B := by
    exact hlogJ'.trans ((mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ L^2) hP).trans (hB 2 (by omega))) hK))
  have hL₁ : (pc:ℝ)*(1+H₁) ≤ 2*(1+K)*(P*L) := by
    calc
      _  ≤  (2*P)*((1+K)*L) := mul_le_mul hpc' hH₁B hH₁' (by positivity)
      _ = _ := by ring
  have hN₁ := hL₁.trans (mul_le_mul_of_nonneg_left (by simpa using hB 1 (by omega))
    (by positivity : 0 ≤ 2*(1+K)))
  have hN₂ : (ps:ℝ)*(1+H₂)  ≤  (U+1)*(1+K)*B := by
    calc
      _  ≤  ((U+1)*P*L^m)*((1+K)*L) := mul_le_mul hps' hH₂B (by linarith) (by positivity)
      _ = (U+1)*(1+K)*(P*L^(m+1)) := by rw [pow_succ]; ring
      _  ≤  _ := mul_le_mul_of_nonneg_left (hB (m+1) (by omega)) (by positivity)
  have hN₃ : J*((pc:ℝ)*(1+H₁)) ≤ 2*K*(1+K)*B := by
    calc
      _  ≤  (K*L^2)*(2*(1+K)*(P*L)) := mul_le_mul hJK hL₁ (by positivity) (by positivity)
      _ = 2*K*(1+K)*(P*L^3) := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_left (hB 3 (by omega)) (by positivity)
  have hlogB := mul_le_mul_of_nonneg_left hB₁ hlog₃
  have hLB : L ≤ B := (le_mul_of_one_le_left hL₀.le hP).trans (by simpa using hB 1 (by omega))
  constructor
  · have hnB : (n:ℝ) ≤ n₀+1 := (Nat.ceil_lt_add_one (show 0 ≤ n₀ by linarith)).le
    rw [mul_assoc]
    change (n:ℝ)  ≤  C*B
    unfold n₀ C at *
    nlinarith [mul_nonneg (show 0 ≤ (U+1)*(1+K)+2*K*(1+K)+Real.log 3+4 by positivity) hB₀]
  · rw [mul_assoc]
    change t  ≤  C*B
    unfold t C
    nlinarith [mul_nonneg (show 0 ≤ 1+K+2*(1+K) by positivity) hB₀]

end ChaosF.S7
