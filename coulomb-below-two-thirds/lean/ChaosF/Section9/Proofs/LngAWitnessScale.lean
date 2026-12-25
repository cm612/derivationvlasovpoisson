module

public import ChaosF.Section9.Proofs.LngAWitnessEdge

/-! # Conditional costs of the three kinds of slow source encounters -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

noncomputable def lngA_wexp : ℝ := 1 + 3*xT + 2*xD + 4*xVd - xchi

lemma lngA_witness_scale {N : ℕ} (hN : 1 ≤ N) (K C b m : ℝ) (hK : 1 ≤ K)
    (hc : 0 < C) (hb : 0 < b) (hm : 0 < m) :
    let F := fun x => (N : ℝ) * (C * K^6 * sc (3*xT + 2*x + 4*xVd) N)
    let M := (N : ℝ) * (m * sc xrho N / (N : ℝ))
    let B := (N : ℝ) * (b / (N : ℝ))
    let R := K^12 * sc lngA_wexp N
    F xDd ≤ C * R ∧ F xf * M ≤ C*m * R ∧ F xD * F xf ≤ C*C * R ∧
      F xf * B * M ≤ C*m*b * R := by
  intro F M B R
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hF (x : ℝ) :
      F x = C * K^6 * sc (1+(3*xT+2*x+4*xVd)) N := by
    dsimp only [F]
    rw [gt_sc_add 1 _ N hN, show sc 1 N = (N : ℝ) from Real.rpow_one _]
    ring
  have hM : M = m * sc xrho N := by unfold M; field_simp
  have hB : B = b := by unfold B; field_simp
  have hpow : K^6 ≤ K^12 := pow_le_pow_right₀ hK (by omega)
  have hle (x : ℝ) (hx : x ≤ lngA_wexp) : K^6 * sc x N ≤ R :=
    mul_le_mul hpow (gt_sc_le _ _ N hN hx) (gt_sc_pos _ _ hN).le (by positivity)
  have hsec : F xf * M ≤ C*m * R := by
    rw [hF,hM]
    calc
      _ = C*m * (K^6 * sc (1+(3*xT+2*xf+4*xVd)+xrho) N) := by
        rw [gt_sc_add _ xrho N hN]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hle _ (by
        norm_num [lngA_wexp,xchi,xrho,xT,xD,xf,xDd,xVd,xs,eta,min_def])) (by positivity)
  refine ⟨?_,hsec,?_,?_⟩
  · rw [hF,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle _ (by
      norm_num [lngA_wexp,xchi,xT,xD,xf,xDd,xVd,xs,eta,min_def])) hc.le
  · rw [hF,hF]
    calc
      _ = C*C * (K^12 * sc (1+(3*xT+2*xD+4*xVd)+(1+(3*xT+2*xf+4*xVd))) N) := by
        rw [gt_sc_add (1+(3*xT+2*xD+4*xVd)) (1+(3*xT+2*xf+4*xVd)) N hN]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (gt_sc_le _ _ N hN (by norm_num [lngA_wexp,xchi,xT,xD,xf,xDd,xVd,xs,eta,min_def]))
          (by positivity)) (by positivity)
  · rw [hB,mul_right_comm (F xf),mul_right_comm (C*m)]
    exact mul_le_mul_of_nonneg_right hsec hb.le

end ChaosF.Proofs
