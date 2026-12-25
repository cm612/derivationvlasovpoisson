module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section7.Proofs.PthScales

/-! # Scale bounds for the exterior displacement of a small pair -/

@[expose] public section

namespace ChaosF.Proofs

open S7

private lemma out_small_power_terms {N : ℕ} (hN : 2 ≤ N) (E : Env) (hβ : E.β ≤ 739 / 1000)
    {h v : ℝ} (hh : h = sch1 N ∨ h = scHm N) (hv : E.ε N ≤ v) :
    h ^ 2 * (scD N * likelihoodScale N ^ (1 / 3 : ℝ) + charge N / scDprime N ^ 2) +
        pPlus h N * charge N + h * charge N / (scd1 N * (scu0 N * E.ε N / v)) ≤
      5 * ((N : ℝ) ^ (-0.000061 : ℝ) * v) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  obtain ⟨e, he, helo, hehi⟩ : ∃ e : ℝ, h = (N : ℝ) ^ e ∧ -0.233783 ≤ e ∧ e ≤ -0.219583 := by
    rcases hh with h₁ | h₂
    · refine ⟨-0.219583, ?_, by norm_num, le_rfl⟩
      rw [h₁, sch1, powScale]; congr 1; norm_num [eta]
    · refine ⟨-0.233783, ?_, le_rfl, by norm_num⟩
      rw [h₂, scHm, powScale]; congr 1; norm_num [eta]
  have hε : E.ε N = (N : ℝ) ^ (-E.β) := rfl
  have hv0 : 0 < v := (Real.rpow_pos_of_pos hn (-E.β)).trans_le hv
  have hβ' : (N : ℝ) ^ (-0.739 : ℝ) ≤ v :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hβ])).trans hv
  let P := (N : ℝ) ^ (-0.739061 : ℝ)
  have hPv : P ≤ (N : ℝ) ^ (-0.000061 : ℝ) * v := by
    calc
      P = (N : ℝ) ^ (-0.000061 : ℝ) * (N : ℝ) ^ (-0.739 : ℝ) := by
        rw [← Real.rpow_add hn]; unfold P; congr 1; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ' (Real.rpow_nonneg hn.le _)
  have hq : charge N = (N : ℝ) ^ (-1 : ℝ) := by simp [charge, Real.rpow_neg_one]
  have hDp : scD N * likelihoodScale N ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-0.299895 : ℝ) := by
    rw [scD, likelihoodScale, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    congr 1
    norm_num [eta]
  have hD' : scDprime N = (N : ℝ) ^ (-0.350052 : ℝ) := by
    unfold scDprime powScale; congr 1; norm_num [eta]
  have hd : scd1 N = (N : ℝ) ^ (-0.390269 : ℝ) := by
    unfold scd1 powScale; congr 1; norm_num [eta]
  have hu : scu0 N = (N : ℝ) ^ (-0.090253 : ℝ) := by
    unfold scu0 powScale; congr 1; norm_num [eta]
  have hfirst : h ^ 2 * (scD N * likelihoodScale N ^ (1 / 3 : ℝ)) ≤ P := by
    rw [he, hDp, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith only [hehi])
  have hsecond : h ^ 2 * (charge N / scDprime N ^ 2) ≤ P := by
    rw [he, hq, hD', ← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
      ← Real.rpow_sub hn, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith only [hehi])
  have hcut : hc h N = (N : ℝ) ^ (-0.279816 : ℝ) := by
    have heq : scD N * scW N ^ (-(2 / 3 : ℝ)) = (N : ℝ) ^ (-0.279816 : ℝ) := by
      rw [scD, scW, powScale, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
      congr 1
      norm_num [eta]
    rw [hc, heq, he, min_eq_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [helo]))]
  have hmu : muPlus h N ≤ 2 * (N : ℝ) ^ (0.060233 : ℝ) := by
    have hOne : 1 ≤ (N : ℝ) ^ (0.060233 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hquot : h / hc h N ≤ (N : ℝ) ^ (0.060233 : ℝ) := by
      rw [hcut, he, ← Real.rpow_sub hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hehi])
    unfold muPlus
    linarith only [hOne, hquot]
  have hthird : pPlus h N * charge N ≤ 2 * P := by
    calc
      _ ≤ (likelihoodScale N * (2 * (N : ℝ) ^ (0.060233 : ℝ))) * charge N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu (by unfold likelihoodScale; positivity))
          (by unfold charge; positivity)
      _ = 2 * (N : ℝ) ^ (-0.839452 : ℝ) := by
        rw [hq, likelihoodScale, ← mul_left_comm, mul_assoc, ← Real.rpow_add hn, ← Real.rpow_add hn]
        congr 2
        norm_num [eta]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
  have hfourth : h * charge N / (scd1 N * (scu0 N * E.ε N / v)) ≤ (N : ℝ) ^ (-0.000061 : ℝ) * v := by
    rw [hq, hd, hu, he, hε]
    have heq : (N : ℝ) ^ e * (N : ℝ) ^ (-1 : ℝ) /
        ((N : ℝ) ^ (-0.390269 : ℝ) * ((N : ℝ) ^ (-0.090253 : ℝ) * (N : ℝ) ^ (-E.β) / v)) =
        ((N : ℝ) ^ e * (N : ℝ) ^ (-1 : ℝ) /
          ((N : ℝ) ^ (-0.390269 : ℝ) * ((N : ℝ) ^ (-0.090253 : ℝ) * (N : ℝ) ^ (-E.β)))) * v := by
      have hpow (e : ℝ) : (N : ℝ) ^ e ≠ 0 := (Real.rpow_pos_of_pos hn e).ne'
      field_simp [hpow, hv0.ne']
    rw [heq, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_sub hn]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hehi, hβ])) hv0.le
  rw [mul_add]
  linarith only [hfirst, hsecond, hthird, hfourth, hPv]

/-- The three exterior contributions gain a uniform power over the
separation scale, including at the upper endpoint of the cutoff range. -/
theorem out_small_scale (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (E : Env), 7 / 10 ≤ E.β → E.β ≤ 739 / 1000 →
      ∀ (h v : ℝ), (h = sch1 N ∨ h = scHm N) → E.ε N ≤ v →
        C * logScale N ^ m *
          (h ^ 2 * (scD N * likelihoodScale N ^ (1 / 3 : ℝ) + charge N / scDprime N ^ 2) +
            pPlus h N * charge N + h * charge N / (scd1 N * (scu0 N * E.ε N / v))) ≤
          powScale (-40) N * v := by
  obtain ⟨N₀, hsmall⟩ := pth_log_small (5 * C) 0.000021 m (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN hN2 E _ hβ h v hh hv
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hn : (0 : ℝ) < N := by linarith only [hn2]
  have hv0 : 0 ≤ v := (Real.rpow_nonneg hn.le (-E.β)).trans hv
  have hL : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_nonneg (by linarith only [hn2])
  have hs := (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp (hsmall N hN)
  have hgain : 5 * C * logScale N ^ m ≤ (N : ℝ) ^ (0.000021 : ℝ) := by
    linarith only [hs, Real.rpow_nonneg hn.le (0.000021 : ℝ)]
  calc
    _ ≤ C * logScale N ^ m * (5 * ((N : ℝ) ^ (-0.000061 : ℝ) * v)) :=
      mul_le_mul_of_nonneg_left (out_small_power_terms hN2 E hβ hh hv) (by positivity)
    _ = (5 * C * logScale N ^ m) * ((N : ℝ) ^ (-0.000061 : ℝ) * v) := by ring
    _ ≤ (N : ℝ) ^ (0.000021 : ℝ) * ((N : ℝ) ^ (-0.000061 : ℝ) * v) :=
      mul_le_mul_of_nonneg_right hgain (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hn, powScale]
      congr 2
      norm_num [eta]

end ChaosF.Proofs
