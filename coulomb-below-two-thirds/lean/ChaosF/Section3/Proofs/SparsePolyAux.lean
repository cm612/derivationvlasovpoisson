module

public import ChaosF.Section3.Proofs.SparseSum
public import ChaosF.Section3.Proofs.SparseDlow4
public import ChaosF.Section3.Proofs.SparseNum

/-! # Part F, Section 3: auxiliary counts for the polynomial bound `sp9_poly` (sizes and centres) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma sp9_inv_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (h : a⁻¹ ≤ x) : 1 / x ≤ a := by
  rw [div_le_iff₀ hx]
  have := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_inv_cancel₀ ha.ne'] at this
  linarith

lemma sp9_logScale_le (N : ℕ) (hN : 2 ≤ N) : logScale N ≤ N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  show Real.log (2 * (N : ℝ)) ≤ N
  rw [Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
  have h2 := Real.log_two_lt_d9
  linarith

lemma sp9_sizes (P : Params) (c C₁ : ℝ) (m : ℕ) (hc : 0 < c) (hN : 2 ≤ N) (hA : P.Admissible N c C₁ m)
    (hbig : 3 * C₁ ≤ (N : ℝ)) (R : ℝ) :
    ((ss_sizes P N R).card : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * N := by
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr := sd_Rmax_le P hc.le hN hA hbig
  have hRmpos : 0 < P.Rmax N := by
    unfold Params.Rmax
    exact mul_pos (sn_pow_pos hN _) (sn_R0_pos P N hN hp (by linarith) hW hWr)
  have hcard := ss_card P N hN R (m + 1) hWr hRmpos hRm
  have hL := sp9_logScale_le N hN
  have hK : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3 := by positivity
  calc _ ≤ _ := hcard
    _ ≤ _ := mul_le_mul_of_nonneg_left hL hK

lemma sp9_ctr : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (V : ℝ) (M₀ m : ℕ), 1 ≤ N → 0 < V →
    (N : ℝ) ^ (-(m : ℝ)) ≤ V →
    ((st_ctr V ((N : ℝ) ^ M₀)).card : ℝ) ≤ C * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 := by
  obtain ⟨C, hC, h⟩ := sb_count
  refine ⟨C, hC, fun N V M₀ m hN hV hWm => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpow : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  have ham : 0 < (N : ℝ) ^ m := pow_pos hN0 m
  have hinvV : 1 / V ≤ (N : ℝ) ^ m := sp9_inv_le ham hV (by rw [← hpow]; exact hWm)
  have hM : (0 : ℝ) ≤ (N : ℝ) ^ M₀ := by positivity
  have hdiv : (N : ℝ) ^ M₀ / V ≤ (N : ℝ) ^ (M₀ + m) := by
    rw [pow_add, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinvV hM
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (M₀ + m) := one_le_pow₀ hN1
  have hρ1 : (1 : ℝ) ≤ (N : ℝ) ^ M₀ / V + 1 := by
    have : 0 ≤ (N : ℝ) ^ M₀ / V := div_nonneg hM hV.le
    linarith
  have hsub := h V ((N : ℝ) ^ M₀ / V + 1) (st_ctr V ((N : ℝ) ^ M₀)) hV hρ1
    (fun c hc => ((st_mem hV c).1 hc).1) 0
  have hfilt : (st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖(0 : Phase) - q‖ ≤
      ((N : ℝ) ^ M₀ / V + 1) * V) = st_ctr V ((N : ℝ) ^ M₀) := by
    apply Finset.filter_true_of_mem
    intro q hq
    have hq' := ((st_mem hV q).1 hq).2
    rw [zero_sub, norm_neg]
    have : ((N : ℝ) ^ M₀ / V + 1) * V = (N : ℝ) ^ M₀ + V := by
      field_simp
    rw [this]
    linarith
  rw [hfilt] at hsub
  have hρle : (N : ℝ) ^ M₀ / V + 1 ≤ 2 * (N : ℝ) ^ (M₀ + m) := by linarith
  calc ((st_ctr V ((N : ℝ) ^ M₀)).card : ℝ) ≤ C * ((N : ℝ) ^ M₀ / V + 1) ^ 6 := hsub
    _ ≤ C * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hρle 6) hC.le

end ChaosF.Proofs
