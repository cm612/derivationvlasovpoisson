module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # A common threshold for the target scale estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Classical

theorem lngC_target_large (P : Pm) (hκ : 0 < P.κ) (C R A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      sc (P.κ / 1000) N + max R 1 ≤ sc (P.κ / 400) N ∧
      (C + 1) * (logScale N + 1) ≤ sc (P.κ / 1000) N ∧
      logScale N ^ 4 ≤ sc (1 / 100000) N ∧ sc xT N ≤ sc xr N / 4 ∧
      sc (-(1 / 100000)) N ≤ 1 / 4 ∧ 102 ≤ P.Lv N ∧
      (∀ i : Prop, (if i then sc xf N else 2 * sc xD N) ≤ sc xr N / 4) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ A * logScale N → b ≤ B * logScale N →
        a ≤ sc (P.κ / 100) N ∧ b ≤ sc P.κ N ∧ 4 * a * (b + 1) ≤ sc (P.κ / 1000) N := by
  let δ := (1 / 100000 : ℝ)
  let ε := min δ (P.κ / 1000)
  let K := 110 + |R| + 2 * |C + 1| + A + B + 4 * A * (B + 1)
  have hAB : 0 ≤ 4 * A * (B + 1) := by positivity
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨N₀, h₀⟩ := pth_log_small K ε 4 (lt_min (by norm_num [δ]) (by linarith))
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one hN
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hscale : K * l ^ 4 ≤ sc ε N := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hp ε)).mp (h₀ N hN₀)
    change K * l ^ 4 ≤ _
    exact h.trans (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (by norm_num))
  have small {d e : ℝ} {m : ℕ} (hd : d ≤ K) (hm : m ≤ 4) (he : ε ≤ e) :
      d * l ^ m ≤ sc e N :=
    ((mul_le_mul_of_nonneg_right hd (pow_nonneg hl₀ _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hm) hK).trans hscale)).trans
        (Real.rpow_le_rpow_of_exponent_le hn he)
  have small0 {d e : ℝ} (hd : d ≤ K) (he : ε ≤ e) : d ≤ sc e N := by
    simpa only [pow_zero, mul_one] using small (m := 0) hd (by norm_num) he
  have heκ : ε ≤ P.κ / 1000 := min_le_right _ _
  have heδ : ε ≤ δ := min_le_left _ _
  have h8 : (8 : ℝ) ≤ sc δ N := small0
    (by unfold K; linarith [abs_nonneg R, abs_nonneg (C + 1)]) heδ
  have hκ₁ : 1 ≤ sc (P.κ / 1000) N := Real.one_le_rpow hn (by linarith)
  have hR : 1 + max R 1 ≤ K := by
    have hR' : max R 1 ≤ |R| + 1 :=
      max_le (by linarith [le_abs_self R]) (by linarith [abs_nonneg R])
    unfold K
    linarith [abs_nonneg (C + 1)]
  have hgap (x : ℝ) (hx : δ + x ≤ xr) : 8 * sc x N ≤ sc xr N := calc
    _ ≤ sc δ N * sc x N := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hp.le _)
    _ = sc (δ + x) N := (Real.rpow_add hp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ sc (P.κ / 1000) N + max R 1 * sc (P.κ / 1000) N :=
        add_le_add le_rfl (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) hκ₁)
      _ = (1 + max R 1) * sc (P.κ / 1000) N := by ring
      _ ≤ sc (P.κ / 1000) N * sc (P.κ / 1000) N :=
        mul_le_mul_of_nonneg_right (small0 hR heκ) (Real.rpow_nonneg hp.le _)
      _ ≤ _ := by
        unfold sc
        rw [← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · calc
      _ ≤ |C + 1| * (l + 1) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ (2 * |C + 1|) * l := by
        linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (C + 1))]
      _ ≤ _ := by
        simpa only [pow_one] using small (m := 1)
          (show 2 * |C + 1| ≤ K by unfold K; linarith [abs_nonneg R]) (by norm_num) heκ
  · simpa only [one_mul] using small (m := 4)
      (show (1 : ℝ) ≤ K by unfold K; linarith [abs_nonneg R, abs_nonneg (C + 1)]) le_rfl heδ
  · have h := hgap xT (by norm_num [δ, xT, xr, eta])
    linarith only [h, (show 0 ≤ sc xT N from Real.rpow_nonneg hp.le xT)]
  · change (N : ℝ) ^ (-δ) ≤ _
    rw [Real.rpow_neg hp.le]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4) ((by norm_num : (4 : ℝ) ≤ 8).trans h8)).trans_eq
      (by norm_num)
  · exact small0 (by unfold K; linarith [abs_nonneg R, abs_nonneg (C + 1)])
      (heκ.trans (by linarith : P.κ / 1000 ≤ P.κ / 20))
  · intro i
    by_cases hi : i
    · rw [ite_eq_left hi]
      have h := hgap xf (by norm_num [δ, xf, xr, eta])
      linarith only [h, (show 0 ≤ sc xf N from Real.rpow_nonneg hp.le xf)]
    · rw [ite_eq_right hi]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by
        linarith only [hgap xD (by norm_num [δ, xD, xr, eta])])
  · intro a b ha hb hab hbb
    have hAl : A * l ≤ sc (P.κ / 100) N := by
      simpa only [pow_one] using small (m := 1) (show A ≤ K by
        unfold K; linarith [abs_nonneg R, abs_nonneg (C + 1)]) (by norm_num)
        (heκ.trans (by linarith : P.κ / 1000 ≤ P.κ / 100))
    have hBl : B * l ≤ sc P.κ N := by
      simpa only [pow_one] using small (m := 1) (show B ≤ K by
        unfold K; linarith [abs_nonneg R, abs_nonneg (C + 1)]) (by norm_num)
        (heκ.trans (by linarith : P.κ / 1000 ≤ P.κ))
    refine ⟨hab.trans hAl, hbb.trans hBl, ?_⟩
    have hplus : b + 1 ≤ (B + 1) * l := by linarith
    calc
      _ ≤ (4 * (A * l)) * ((B + 1) * l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hab (by norm_num)) hplus (by positivity) (by positivity)
      _ = (4 * A * (B + 1)) * l ^ 2 := by ring
      _ ≤ _ := small (by unfold K; linarith [abs_nonneg R, abs_nonneg (C + 1)]) (by norm_num) heκ

end ChaosF.Proofs
