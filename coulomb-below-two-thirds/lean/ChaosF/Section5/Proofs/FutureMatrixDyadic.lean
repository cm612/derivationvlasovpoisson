module
public import ChaosF.Section5.Proofs.FutureMatrixTime

@[expose] public section
namespace ChaosF.Proofs

/-- A finite inverse-cube dyadic envelope with logarithmic many
scales. The smallest retained ball has radius at least d/4. -/
theorem future_matrix_dyadic (d : ℝ) (hd : 0<d) (hd1 : d≤1) :
    ∃ K : ℕ,1≤K ∧ 2/d≤(2:ℝ)^K ∧ (2:ℝ)^K≤4/d ∧
      (K:ℝ)≤5*(1+|Real.log d|) := by
  let a := Real.logb 2 (2/d)
  have ha : 0≤a := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
  have hpow : (2:ℝ)^a=2/d := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  let K := ⌈a⌉₊
  have hKa := Nat.le_ceil a
  have hKlt := Nat.ceil_lt_add_one ha
  have hl : 2/d≤(2:ℝ)^K := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hKa
    rwa [hpow,Real.rpow_natCast] at hh
  have hu : (2:ℝ)^K≤4/d := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hKlt.le
    rw [Real.rpow_natCast,Real.rpow_add (by norm_num),hpow,Real.rpow_one] at hh
    change (2:ℝ)^K≤2/d*2 at hh
    exact hh.trans_eq (by ring)
  have hK1 : 1≤K := by
    by_contra! hn
    have hzero : K=0 := by omega
    rw [hzero,pow_zero] at hl
    have hh := (div_le_iff₀ hd).mp hl
    linarith
  refine ⟨K,hK1,hl,hu,?_⟩
  have hlog : a*Real.log 2=Real.log (2/d) := by unfold a; rw [Real.logb,div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
  have hlog2 := Real.log_two_gt_d9
  have hlog' : Real.log (2/d)≤1+|Real.log d| := by
    rw [Real.log_div (by norm_num) hd.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),neg_le_abs (Real.log d)]
  have hla : a*0.69≤1+|Real.log d| := by
    exact (mul_le_mul_of_nonneg_left (by linarith : (0.69:ℝ)≤Real.log 2) ha).trans (hlog.trans_le hlog')
  linarith [abs_nonneg (Real.log d)]

/-- Pointwise dyadic inverse cube envelope (no assumption on the distance). -/
theorem future_matrix_cube_dom (d R : ℝ) (hd : 0<d) (hR : 0≤R)
    (K : ℕ) (hK : 2/d≤(2:ℝ)^K) :
    (max d R^3)⁻¹ ≤ 1+∑ k∈Finset.range K, (if R≤(1/2:ℝ)^k then (8:ℝ)^(k+1) else 0) := by
  let b := max d R
  have hb : 0<b := hd.trans_le (le_max_left _ _)
  have hdb : d≤b := le_max_left _ _
  have hRb : R≤b := le_max_right _ _
  have hsum : 0≤∑ k∈Finset.range K,(if R≤(1/2:ℝ)^k then (8:ℝ)^(k+1) else 0) :=
    Finset.sum_nonneg fun k _=>by split_ifs <;> norm_num
  change (b^3)⁻¹≤_
  by_cases h : 1<b
  · exact (inv_le_one_of_one_le₀ (one_le_pow₀ h.le)).trans (le_add_of_nonneg_right hsum)
  · have hb1 : b≤1 := le_of_not_gt h
    have hx : 1≤1/b := by rw [le_div_iff₀ hb]; simpa using hb1
    obtain ⟨n,hn1,hn2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
    have hnK : n<K := by
      have h₁ : 1/b<2/d := by
        rw [div_lt_div_iff₀ hb hd]; linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hn1.trans_lt (h₁.trans_le hK))
    have hRn : R≤(1/2:ℝ)^n := by
      have h₁ : b≤1/(2:ℝ)^n := by
        rw [le_div_iff₀ (by positivity)]
        have hh := (le_div_iff₀ hb).mp hn1
        nlinarith
      exact hRb.trans (by simpa [one_div_pow] using h₁)
    have hterm : (8:ℝ)^(n+1)≤∑ k∈Finset.range K,(if R≤(1/2:ℝ)^k then (8:ℝ)^(k+1) else 0) := by
      rw [← (if_pos hRn : (if R≤(1/2:ℝ)^n then (8:ℝ)^(n+1) else 0)=(8:ℝ)^(n+1))]
      exact Finset.single_le_sum (f:=fun k=>if R≤(1/2:ℝ)^k then (8:ℝ)^(k+1) else 0)
        (fun k _=>by split_ifs <;> norm_num) (Finset.mem_range.mpr hnK)
    have hcube : (b^3)⁻¹≤(8:ℝ)^(n+1) := by
      have hh := pow_le_pow_left₀ (by positivity : 0≤1/b) hn2.le 3
      rw [div_pow,one_pow,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^3=8 by norm_num] at hh
      simpa only [one_div] using hh
    exact (hcube.trans hterm).trans (le_add_of_nonneg_left zero_le_one)

/-- Every dyadic radius in the truncation lies above d/4, which is
the ingredient in the two-time moment estimate. -/
theorem future_matrix_radius (d : ℝ) (hd : 0<d) (K k : ℕ) (hK : (2:ℝ)^K≤4/d) (hk : k<K) :
    d/4≤(1/2:ℝ)^k := by
  have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk.le).trans hK
  rw [one_div_pow]
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^k)).mpr
  have h := (le_div_iff₀ hd).mp hh
  nlinarith

end ChaosF.Proofs
