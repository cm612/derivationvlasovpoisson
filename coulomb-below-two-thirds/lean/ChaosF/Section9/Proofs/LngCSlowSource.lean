module

public import ChaosF.Section9.Proofs.LngCCapPath
public import ChaosF.Section9.Proofs.LngCSlowLog

/-! Velocity drift and logarithmic bounds for the slow-source calculation. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open Set S9

lemma lngC_slow_source {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (H : Entries N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    {t U Cf : ℝ} (ht : t ≤ D.tf) (_hU : 0 < U) (hC : 0 ≤ Cf) (hCU : Cf * t ≤ U / 16)
    (hF : ∀ i, ∀ u ∈ Icc 0 t, ‖E f (D.t₀ + u) (D.bar u i).1‖ ≤ Cf)
    (hvel : ∀ u ∈ Icc 0 t, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U / 16)
    (i : Fin N) (u v : ℝ) (hu : u ∈ Icc 0 t) (hv : v ∈ Icc 0 t) (he : u < entry D H i) :
    ‖(D.γ u i).2 - (D.bar v i).2‖ ≤ U / 8 := by
  have hlip := lngC_cap_Vf_lip D hD hpad ht i (hF i) hv hu
  unfold cp_cap_Vf at hlip
  rw [cp_cap_clamp_id hu, cp_cap_clamp_id hv] at hlip
  have hdist : ‖u - v‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hd := hlip.trans ((mul_le_mul_of_nonneg_left hdist hC).trans hCU)
  have h := norm_sub_le_norm_sub_add_norm_sub (D.γ u i).2 (D.bar u i).2 (D.bar v i).2
  linarith [hvel u hu i he.le]

lemma lngC_slow_logs {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : (N : ℝ)⁻¹ ≤ ε)
    (x y : Phase) (d : Pos) (hx : ‖x‖ ≤ (N : ℝ) ^ 3) (hy : ‖y‖ ≤ (N : ℝ) ^ 3) (hd : ‖d‖ = 1) :
    |lngC_slow_log ε (inner ℝ d (x.1 - y.1))| ≤ 100 * logScale N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hε0 : 0 < ε := (inv_pos.mpr hn0).trans_le hε
  have hr : |inner ℝ d (x.1 - y.1)| ≤ 2 * (N : ℝ) ^ 3 := by
    have h := abs_real_inner_le_norm d (x.1 - y.1)
    rw [hd, one_mul] at h
    linarith [h.trans (norm_sub_le x.1 y.1), (norm_fst_le x).trans hx, (norm_fst_le y).trans hy]
  have hdiv : 2 * (N : ℝ) ^ 3 / ε ≤ 2 * (N : ℝ) ^ 4 := by
    calc
      _ ≤ 2 * (N : ℝ) ^ 3 / (N : ℝ)⁻¹ := div_le_div_of_nonneg_left (by positivity) (by positivity) hε
      _ = _ := by rw [div_inv_eq_mul]; ring
  have hpow : 1 ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  calc
    _ ≤ Real.log (1 + 2 * (N : ℝ) ^ 3 / ε) := lngC_slow_log_bound hε0 hr
    _ ≤ Real.log ((2 * (N : ℝ)) ^ 4) := by
      apply Real.log_le_log (by positivity)
      nlinarith only [hdiv, hpow]
    _ = 4 * logScale N := by
      rw [Real.log_pow]
      rfl
    _ ≤ 100 * logScale N :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg (by linarith : 1 ≤ 2 * (N : ℝ)))

end ChaosF.Proofs
