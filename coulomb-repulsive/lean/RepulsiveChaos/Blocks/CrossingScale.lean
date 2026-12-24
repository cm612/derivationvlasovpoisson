module
public import RepulsiveChaos.Infra.Scales
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Scale facts for the regular-crossing assembly (RC8): polylog-times-power vanishing and
the exponent identities for `scatterS`, `blockH`, `bumpW`, `groupRadius`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Polylogarithm times a negative power is eventually at most one. -/
lemma poly_log_small (k : ℕ) (γ C : ℝ) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → C * logScale N ^ k * (N:ℝ)^(-γ) ≤ 1 := by
  obtain ⟨C₁, hC₁, hL⟩ := log_power_small k (γ/2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (((C*C₁ + 1))^(2/γ))
  refine ⟨N₀, fun N hN h2 => ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP : C*C₁ + 1 ≤ (N:ℝ)^(γ/2) := by
    have hbase : (0:ℝ) ≤ C*C₁ + 1 := by positivity
    have hle : ((C*C₁ + 1))^(2/γ) ≤ (N:ℝ) :=
      le_trans hN₀ (by exact_mod_cast hN)
    have h3 : ((C*C₁ + 1)^(2/γ)) ^ (γ/2) ≤ (N:ℝ)^(γ/2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hle (by linarith)
    rw [← Real.rpow_mul hbase] at h3
    have e : 2/γ * (γ/2) = 1 := by field_simp
    rw [e, Real.rpow_one] at h3
    exact h3
  have hLk : logScale N ^ k ≤ C₁ * (N:ℝ)^(γ/2) := hL N (by omega)
  set P := (N:ℝ)^(γ/2) with hPdef
  have hPpos : 0 < P := Real.rpow_pos_of_pos hNpos _
  have hsq : (N:ℝ)^(-γ) = P⁻¹ * P⁻¹ := by
    calc (N:ℝ)^(-γ) = (N:ℝ)^(-(γ/2) + -(γ/2)) := by congr 1; ring
      _ = (N:ℝ)^(-(γ/2)) * (N:ℝ)^(-(γ/2)) := Real.rpow_add hNpos _ _
      _ = P⁻¹ * P⁻¹ := by rw [Real.rpow_neg hNpos.le, hPdef]
  have h1 : C * logScale N ^ k ≤ C * (C₁ * P) := mul_le_mul_of_nonneg_left hLk hC
  have h2 : C * logScale N ^ k * (N:ℝ)^(-γ) ≤ C * (C₁ * P) * (N:ℝ)^(-γ) :=
    mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
  rw [hsq] at h2
  have h3 : C * (C₁ * P) * (P⁻¹ * P⁻¹) = (C*C₁) / P := by
    field_simp
  have h4 : (C*C₁) / P ≤ 1 := by
    rw [div_le_one hPpos]
    linarith [hP]
  rw [hsq]
  linarith [h2, h3, h4]

/-- Scatter scale squared as a power. -/
lemma scatterS_sq_eq (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    scatterS δ N ^ 2 = (N:ℝ)^(-1/3 - δ) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scatterS
  rw [Real.sq_sqrt (div_nonneg (by unfold charge; positivity) (by unfold coreRadius; positivity))]
  unfold charge coreRadius
  have e : (N:ℝ)^(-1/3 - δ) = (N:ℝ)^((-1:ℝ) - (-2/3 + δ)) := by congr 1; ring
  rw [e, Real.rpow_sub hNpos, Real.rpow_neg_one]

/-- Block scale `H = N^{-1/6}`. -/
lemma blockH_eq (N : ℕ) (hN : 1 ≤ N) : blockH N = (N:ℝ)^(-1/6 : ℝ) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold blockH spacingD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
  congr 1; ring

/-- `(bumpW)⁻¹ = N^{1/12 + δ/100}`. -/
lemma bumpW_inv_eq (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (bumpW δ N)⁻¹ = (N:ℝ)^(1/12 + δ/100) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold bumpW
  rw [← Real.rpow_neg hNpos.le]
  congr 1; ring

/-- `bumpW ≤ 1` for `δ > 0`, `N ≥ 1`. -/
lemma bumpW_le_one (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ N) : bumpW δ N ≤ 1 := by
  unfold bumpW
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hN
  · linarith

/-- `spacingD = (N^{-1/6})²`. -/
lemma spacingD_eq_sq (N : ℕ) (hN : 1 ≤ N) : spacingD N = blockH N ^ 2 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [blockH_eq N hN]
  unfold spacingD
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  congr 1; norm_num

/-- Eventually the group radius `logScale N * spacingD N` is at most the bump width. -/
lemma groupRadius_le_bumpW (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → logScale N * spacingD N ≤ bumpW δ N := by
  obtain ⟨N₀, hN₀⟩ := poly_log_small 1 (1/4 - δ/100) 1 (by linarith) zero_le_one
  refine ⟨N₀, fun N hN h2 => ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL' : logScale N * (N:ℝ)^(-(1/4 - δ/100)) ≤ 1 := by
    have := hN₀ N hN h2
    simpa using this
  have hm : (N:ℝ)^(-(1/4 - δ/100)) * (N:ℝ)^(1/4 - δ/100) = 1 := by
    rw [← Real.rpow_add hNpos]; simp
  have hLle : logScale N ≤ (N:ℝ)^(1/4 - δ/100) := by
    calc logScale N = logScale N * ((N:ℝ)^(-(1/4 - δ/100)) * (N:ℝ)^(1/4 - δ/100)) := by rw [hm, mul_one]
      _ = (logScale N * (N:ℝ)^(-(1/4 - δ/100))) * (N:ℝ)^(1/4 - δ/100) := by ring
      _ ≤ 1 * (N:ℝ)^(1/4 - δ/100) := mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg hNpos.le _)
      _ = (N:ℝ)^(1/4 - δ/100) := one_mul _
  unfold spacingD bumpW
  calc logScale N * (N:ℝ)^(-1/3:ℝ) ≤ (N:ℝ)^(1/4 - δ/100) * (N:ℝ)^(-1/3:ℝ) :=
        mul_le_mul_of_nonneg_right hLle (Real.rpow_nonneg hNpos.le _)
    _ = (N:ℝ)^(-1/12 - δ/100) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring

/-- `logScale ≥ 1` for `N ≥ 2`. -/
lemma logScale_ge_one (N : ℕ) (h2 : 2 ≤ N) : 1 ≤ logScale N := by
  have hN : (2:ℝ) ≤ N := by exact_mod_cast h2
  have h4 : Real.log 4 ≤ Real.log (2*N) := Real.log_le_log (by norm_num) (by linarith)
  have h44 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  unfold logScale
  linarith

/-- The scale condition of the exterior step, eventually. -/
lemma hscale_eventual (δ C : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      C * logScale N ^ 4 * scatterS δ N ^ 2 *
        ((bumpW δ N)⁻¹ + blockH N / (logScale N * spacingD N)) ≤ blockH N := by
  obtain ⟨N₁, h1⟩ := poly_log_small 4 (1/12 + 99*δ/100) (2*C) (by linarith) (by linarith)
  obtain ⟨N₂, h2⟩ := poly_log_small 3 δ (2*C) hδ (by linarith)
  refine ⟨max N₁ N₂, fun N hN h2N => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hA := h1 N hN1 h2N
  have hB := h2 N hN2 h2N
  have hN1' : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := logScale N with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (logScale_ge_one N h2N)
  set a : ℝ := (N:ℝ)^(-1/6:ℝ) with hadef
  set b : ℝ := (N:ℝ)^(-δ) with hbdef
  set p : ℝ := (N:ℝ)^(-(1/12 + 99*δ/100)) with hpdef
  have hapos : 0 < a := Real.rpow_pos_of_pos hNpos _
  have hbpos : 0 < b := Real.rpow_pos_of_pos hNpos _
  have hppos : 0 < p := Real.rpow_pos_of_pos hNpos _
  have hH : blockH N = a := blockH_eq N hN1'
  have hSD : spacingD N = a * a := by
    rw [spacingD_eq_sq N hN1', hH]; ring
  have hs2 : scatterS δ N ^ 2 = a * a * b := by
    rw [scatterS_sq_eq δ N hN1', hadef, hbdef]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; ring
  have hWinv := bumpW_inv_eq δ N hN1'
  have key1 : scatterS δ N ^ 2 * (bumpW δ N)⁻¹ = a * p := by
    rw [hs2, hWinv, hadef, hpdef, hbdef]
    rw [show a * a * b = (N:ℝ)^(-1/6:ℝ) * (N:ℝ)^(-1/6:ℝ) * (N:ℝ)^(-δ) from rfl]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
      ← Real.rpow_add hNpos]
    congr 1; ring
  have key2 : scatterS δ N ^ 2 * (blockH N / (L * spacingD N)) = a * b / L := by
    rw [hs2, hH, hSD]
    field_simp
  have hX : C * L ^ 4 * scatterS δ N ^ 2 *
      ((bumpW δ N)⁻¹ + blockH N / (L * spacingD N)) = a * (C * L^4 * p + C * L^3 * b) := by
    have e1 : C * L ^ 4 * scatterS δ N ^ 2 *
        ((bumpW δ N)⁻¹ + blockH N / (L * spacingD N)) =
        C * L^4 * (scatterS δ N ^ 2 * (bumpW δ N)⁻¹) +
          C * L^4 * (scatterS δ N ^ 2 * (blockH N / (L * spacingD N))) := by ring
    rw [e1, key1, key2]
    field_simp
  rw [hX, hH]
  have hsum : C * L^4 * p + C * L^3 * b ≤ 1 := by
    have hA' : 2 * C * L^4 * p ≤ 1 := by
      have := hA; simpa [hpdef] using this
    have hB' : 2 * C * L^3 * b ≤ 1 := by
      have := hB; simpa [hbdef] using this
    nlinarith
  calc a * (C * L^4 * p + C * L^3 * b) ≤ a * 1 := mul_le_mul_of_nonneg_left hsum hapos.le
    _ = a := mul_one a

/-- The block bin count: some `Mb` with `N ≤ 2^Mb W` and `Mb ≤ 6 L`. -/
lemma exists_Mb (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N : ℕ) (h2 : 2 ≤ N) :
    ∃ Mb : ℕ, (N:ℝ) ≤ (2:ℝ)^Mb * bumpW δ N ∧ (Mb:ℝ) ≤ 6 * logScale N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < bumpW δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hex : ∃ m : ℕ, (N:ℝ) ≤ (2:ℝ)^m * bumpW δ N := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((N:ℝ)/bumpW δ N) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    have e : (N:ℝ) = (N:ℝ)/bumpW δ N * bumpW δ N := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right hn.le hW.le
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hL1 := logScale_ge_one N h2
  have hLN : Real.log N ≤ logScale N := by
    unfold logScale
    exact Real.log_le_log hNpos (by linarith)
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp; linarith
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ ((N:ℝ) ≤ (2:ℝ)^m * bumpW δ N) := Nat.find_min hex (by omega)
    push_neg at hmin
    have hlog : Real.log ((2:ℝ)^m * bumpW δ N) < Real.log N :=
      Real.log_lt_log (mul_pos (pow_pos two_pos m) hW) hmin
    rw [Real.log_mul (pow_pos two_pos m).ne' hW.ne', Real.log_pow] at hlog
    have hWlog : Real.log (bumpW δ N) = (-1/12 - δ/100) * Real.log N := by
      unfold bumpW; exact Real.log_rpow hNpos _
    have h2l := Real.log_two_gt_d9
    have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    have hmlog : (m:ℝ) * 0.6931471803 ≤ (m:ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2l.le hm0
    have hc : (-1/12 - δ/100) * Real.log N ≥ -Real.log N := by nlinarith
    have hfin : (m:ℝ) * 0.6931471803 < 2 * logScale N := by
      nlinarith
    rw [hm]
    push_cast
    nlinarith

end RepulsiveChaos
