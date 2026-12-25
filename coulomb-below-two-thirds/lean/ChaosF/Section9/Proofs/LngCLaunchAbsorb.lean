module

public import ChaosF.Section9.Proofs.LngAWitnessScale
public import ChaosF.Section7.Proofs.PthScales

/-! Absorb launch-test rounding and count losses into the source-count power. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

/-- The near tube and witness costs together leave a power margin for the count losses. -/
theorem lngC_launch_absorb (κ C V : ℝ) (hk : 0 < κ) (hc : 0 < C) (hv : 0 < V) (m₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ P : Pm, P.κ = κ → P.m₀ = m₀ →
      ∀ U q : ℝ, 0 ≤ U →
        q ≤ V * (256 * (P.Lv N) ^ 6 * sc (3 * xT + 2 * xD) N * (U * min 1 (U ^ 3))) →
        81 * logScale N ^ 4 * (1 + C * ((P.Lv N) ^ 12 * sc lngA_wexp N) * (N * q)) *
            ((P.m₀ : ℝ) * P.m₀) ≤
          (N : ℝ) ^ P.κ * (1 + sc (2 * (1 + 3 * xT + 2 * xD) + 4 * xVd - xchi) N *
            (U * min 1 (U ^ 3))) := by
  let A : ℝ := max 1 (C * V * 256)
  obtain ⟨N₀, hN₀⟩ := pth_log_small (81 * (m₀ : ℝ) * m₀ * A) (κ / 10) 4 (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hlarge hN P hPk hPm U q hU hq
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNp : (0 : ℝ) < N := zero_lt_one.trans_le hNr
  let K := P.Lv N
  let J := U * min 1 (U ^ 3)
  let F := sc (2 * (1 + 3 * xT + 2 * xD) + 4 * xVd - xchi) N
  have hK : 1 ≤ K := Real.one_le_rpow hNr (by rw [hPk]; positivity)
  have hKpos := zero_lt_one.trans_le hK
  have hJ : 0 ≤ J := mul_nonneg hU (le_min zero_le_one (pow_nonneg hU _))
  have hF : 0 < F := gt_sc_pos _ N hN1
  have hw : 0 < sc lngA_wexp N := gt_sc_pos _ N hN1
  have hFa : (N : ℝ) * sc lngA_wexp N * sc (3 * xT + 2 * xD) N = F := by
    rw [show (N : ℝ) = sc 1 N from (Real.rpow_one _).symm, ← gt_sc_add _ _ N hN1,
      ← gt_sc_add _ _ N hN1]
    dsimp only [F]
    congr 1
    unfold lngA_wexp
    ring
  have hmul : C * (K ^ 12 * sc lngA_wexp N) * (N * q) ≤ C * V * 256 * (K ^ 18 * (F * J)) := by
    calc
      _ ≤ C * (K ^ 12 * sc lngA_wexp N) *
          ((N : ℝ) * (V * (256 * K ^ 6 * sc (3 * xT + 2 * xD) N * J))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hNp.le) (by positivity)
      _ = _ := by rw [← hFa]; ring
  have hA : 1 ≤ A := le_max_left _ _
  have hK18 : 1 ≤ K ^ 18 := one_le_pow₀ hK
  have hcount : 1 + C * (K ^ 12 * sc lngA_wexp N) * (N * q) ≤ A * K ^ 18 * (1 + F * J) := by
    calc
      _ ≤ 1 + C * V * 256 * (K ^ 18 * (F * J)) := add_le_add le_rfl hmul
      _ ≤ A * K ^ 18 + A * (K ^ 18 * (F * J)) :=
        add_le_add (one_le_mul_of_one_le_of_one_le hA hK18)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = _ := by ring
  have hlog : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_nonneg (by linarith)
  have habs : (81 * (m₀ : ℝ) * m₀ * A) * logScale N ^ 4 ≤ sc (κ / 10) N :=
    (div_le_one₀ (gt_sc_pos _ N hN1)).mp ((hN₀ N hlarge).trans (by norm_num))
  have hsplit : sc (κ / 10) N * K ^ 18 = (N : ℝ) ^ P.κ := by
    change sc (κ / 10) N * sc (P.κ / 20) N ^ 18 = sc P.κ N
    rw [gt_sc_nat_mul, ← gt_sc_add _ _ N hN1]
    congr 1
    push_cast
    rw [hPk]
    ring
  change 81 * logScale N ^ 4 * (1 + C * (K ^ 12 * sc lngA_wexp N) * (N * q)) *
    ((P.m₀ : ℝ) * P.m₀) ≤ (N : ℝ) ^ P.κ * (1 + F * J)
  rw [hPm]
  calc
    _ ≤ 81 * logScale N ^ 4 * (A * K ^ 18 * (1 + F * J)) * ((m₀ : ℝ) * m₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by positivity)) (by positivity)
    _ = ((81 * (m₀ : ℝ) * m₀ * A) * logScale N ^ 4) * (K ^ 18 * (1 + F * J)) := by ring
    _ ≤ sc (κ / 10) N * (K ^ 18 * (1 + F * J)) := mul_le_mul_of_nonneg_right habs (by positivity)
    _ = _ := by rw [← mul_assoc, hsplit]

end ChaosF.Proofs
