module

public import ChaosF.Section7.Proofs.ArrVisitGrid

/-! # Weighted sums controlled by dyadic exceedance counts -/

@[expose] public section
namespace ChaosF.Proofs

open Set Finset

theorem arr_positive_sum {ι : Type*} (S : Finset ι) (G : Finset ℝ) (w : ι → ℝ)
    (r K : ℝ) (hr : 0 ≤ r) (_hK : 0 ≤ K) (hg : ∀ x ∈ G, 0 ≤ x)
    (hc : ∀ i ∈ S, r ≤ w i → ∃ x ∈ G, x ≤ w i ∧ w i ≤ 2*x)
    (hb : ∀ x ∈ G, x*((S.filter fun i => x ≤ w i).card:ℝ) ≤ K) :
    ∑ i ∈ S, w i ≤ S.card*r + 2*G.card*K := by
  let W (i : ι) (x : ℝ) : ℝ := if x ≤ w i then x else 0
  have hW (i : ι) (x : ℝ) (hx : x ∈ G) : 0 ≤ W i x := by
    dsimp [W]
    split
    · exact hg _ hx
    · exact le_rfl
  have hn (i : ι) : 0 ≤ ∑ x ∈ G, W i x := sum_nonneg fun x hx => hW i x hx
  calc
    _ ≤ ∑ i ∈ S, (r + 2 * ∑ x ∈ G, W i x) := by
      apply sum_le_sum
      intro i hi
      by_cases hw : r ≤ w i
      · obtain ⟨x, hx, hxi, hwi⟩ := hc i hi hw
        have hterm := single_le_sum (f := W i) (fun y hy => hW i y hy) hx
        rw [show W i x = x from if_pos hxi] at hterm
        linarith only [hwi, hterm, hr]
      · linarith only [lt_of_not_ge hw, hn i]
    _ = S.card*r + 2 * ∑ x ∈ G, ∑ i ∈ S, W i x := by
      rw [sum_add_distrib, ← mul_sum, sum_comm (s := S) (t := G)]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      calc
        _ ≤ ∑ x ∈ G, K := by
          apply sum_le_sum
          intro x hx
          simp only [W, ← sum_filter, sum_const, nsmul_eq_mul]
          rw [mul_comm]
          exact hb x hx
        _ = _ := by simp [nsmul_eq_mul]

theorem arr_positive_grid {N : ℕ} (hn : 3 ≤ N) :
    ∃ G : Finset ℝ, (G.card:ℝ) ≤ 64*Real.log N ∧ (G.card:ℝ) ≤ (N:ℝ)^6 ∧
      (∀ x ∈ G, 0 < x) ∧ ∀ w ∈ Icc (((N:ℝ)^10)⁻¹) ((N:ℝ)^6),
        ∃ x ∈ G, x ≤ w ∧ w ≤ 2*x := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hNp : 0 < (N:ℝ) := by linarith
  have hN₁ : (1:ℝ) ≤ N := by linarith
  have ha : 0 < ((N:ℝ)^10)⁻¹ := by positivity
  have hab : ((N:ℝ)^10)⁻¹ ≤ (N:ℝ)^6 :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ hN₁)).trans (one_le_pow₀ hN₁)
  obtain ⟨G, hG, hmem, hcov⟩ := arr_visit_lower_grid ha hab
  have hratio : (N:ℝ)^6 / ((N:ℝ)^10)⁻¹ = (N:ℝ)^16 := by rw [div_inv_eq_mul, ← pow_add]
  rw [hratio, Real.logb, Real.log_pow] at hG
  have hlog₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogp : 0 < Real.log 2 := by linarith
  have hlog : (1:ℝ)/2 ≤ Real.log N :=
    hlog₂.trans (Real.log_le_log (by norm_num) (by linarith))
  have hbound : (G.card:ℝ) ≤ 64 * Real.log N := by
    have hdiv : (16:ℝ) * Real.log N / Real.log 2 ≤ 32 * Real.log N := by
      apply (div_le_iff₀ hlogp).mpr
      nlinarith only [mul_nonneg (show 0 ≤ Real.log N by linarith)
        (show 0 ≤ Real.log 2 - 1/2 by linarith)]
    norm_num at hG
    linarith only [hdiv, hG, hlog]
  refine ⟨G, hbound, hbound.trans ?_, fun x hx => ha.trans_le (hmem x hx).1, hcov⟩
  calc
    _ ≤ 64 * (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos hNp]
    _ ≤ (N:ℝ)^5 * (N:ℝ) :=
      mul_le_mul_of_nonneg_right
        ((by norm_num : (64:ℝ) ≤ 3^5).trans (pow_le_pow_left₀ (by norm_num) hN 5)) hNp.le
    _ = _ := by ring

end ChaosF.Proofs
