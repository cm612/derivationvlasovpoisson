module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section3.Proofs.SparseCells

/-! # Combining the dense omitted-source bounds before the final power gain -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_third_dense_budget {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hs : I.Scales)
    (E : Env) (hβ : BetaRange E.β) (z : ℝ) (hz : E.ε N ≤ z)
    (v Λ : ℝ) (hv : v ≤ logScale N ^ 2) (hΛ : 0 ≤ Λ) :
    let M := charge N / z ^ 2
    let D := 2 * N * scTau N
    let B := 2 * (1 + v) * Λ
    let A := scTau N ^ 2 / powScale 19000 N
    A * (B * (M + D * I.h ^ 2)) +
      charge N * scTau N ^ 2 * (72 * logScale N * B * (M / I.h ^ 3 + D / I.h)) ≤
      1000 * logScale N ^ 3 * Λ * powScale 258612 N := by
  intro M D B A
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hlog := st_logScale_one hN
  have hh : scH N ≤ I.h ∧ I.h ≤ sch1 N := by
    rcases hs with ⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩ <;> rw [hh] <;> constructor
    all_goals first | exact le_rfl | exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hH : 0 < scH N := Real.rpow_pos_of_pos hp _
  have hh₀ : 0 < I.h := hH.trans_le hh.1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hp.le _
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hp _
  have hM₀ : 0 ≤ M := div_nonneg hq (sq_nonneg _)
  have hM : M ≤ powScale 478000 N := calc
    _ ≤ charge N / (E.ε N) ^ 2 :=
      div_le_div_of_nonneg_left hq (pow_pos hε _) (pow_le_pow_left₀ hε.le hz _)
    _ ≤ _ := by
      unfold Env.ε coreRadius powScale charge
      rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      norm_num [eta]
      linarith [hβ.2]
  have hD₀ : 0 ≤ D := by unfold D; positivity
  have hDh : D * I.h ^ 2 ≤ 2 * powScale 478000 N := calc
    _ ≤ D * sch1 N ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀.le hh.2 _) hD₀
    _ = 2 * (N * scTau N * sch1 N ^ 2) := by unfold D; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold scTau sch1 powScale
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  let R := powScale 258612 N
  have hR : 0 ≤ R := Real.rpow_nonneg hp.le _
  have hA : 0 ≤ A := div_nonneg (sq_nonneg _) (Real.rpow_nonneg hp.le _)
  have hfirst : A * (M + D * I.h ^ 2) ≤ 3 * R := calc
    _ ≤ A * (powScale 478000 N + 2 * powScale 478000 N) :=
      mul_le_mul_of_nonneg_left (add_le_add hM hDh) hA
    _ = 3 * (A * powScale 478000 N) := by ring
    _ = _ := by
      unfold A R scTau powScale
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
      congr 2
      norm_num [eta]
  have hsecondM : charge N * scTau N ^ 2 * (M / I.h ^ 3) ≤ R := calc
    _ ≤ charge N * scTau N ^ 2 * (powScale 478000 N / scH N ^ 3) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left hM₀ (pow_pos hH 3) (pow_le_pow_left₀ hH.le hh.1 3)).trans
          (div_le_div_of_nonneg_right hM (pow_nonneg hH.le 3))) (mul_nonneg hq (sq_nonneg _))
    _ ≤ _ := by
      unfold R charge scTau scH powScale
      rw [← Real.rpow_neg_one]
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hsecondD : charge N * scTau N ^ 2 * (D / I.h) ≤ 2 * R := calc
    _ ≤ charge N * scTau N ^ 2 * (D / scH N) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hD₀ hH hh.1) (mul_nonneg hq (sq_nonneg _))
    _ = 2 * (scTau N ^ 3 / scH N) := by unfold D charge; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold R scTau scH powScale
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  let G := A * (M + D * I.h ^ 2) + 72 * logScale N *
    (charge N * scTau N ^ 2 * (M / I.h ^ 3 + D / I.h))
  have hG₀ : 0 ≤ G := by unfold G; positivity
  have hG : G ≤ 219 * logScale N * R := by
    have hs' : charge N * scTau N ^ 2 * (M / I.h ^ 3 + D / I.h) ≤ 3 * R := by
      rw [mul_add]
      linarith
    have hsecond := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 72 * logScale N by positivity)
    have hbase := mul_le_mul_of_nonneg_right hlog hR
    unfold G
    linarith
  have hB : B ≤ 4 * logScale N ^ 2 * Λ := by
    have hl₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 2
    have h' : 2 * (1 + v) ≤ 4 * logScale N ^ 2 := by simp only [one_pow] at hl₂; linarith
    exact mul_le_mul_of_nonneg_right h' hΛ
  calc
    _ = B * G := by unfold G; ring
    _ ≤ (4 * logScale N ^ 2 * Λ) * (219 * logScale N * R) :=
      mul_le_mul hB hG hG₀ (by positivity)
    _ = 876 * logScale N ^ 3 * Λ * R := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity : 0 ≤ logScale N ^ 3)) hΛ) hR

end ChaosF.Proofs
