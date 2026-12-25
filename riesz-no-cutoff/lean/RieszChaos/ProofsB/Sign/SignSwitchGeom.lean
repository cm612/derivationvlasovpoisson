module

public import RieszChaos.ProofsB.Sign.SignInitialPair

/-!
# Geometry and scale estimates for the switch ellipsoid and visit bound
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

lemma closedBall_volume_real_le (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) ≤ 10 * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three]
  have hrew : ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
      = ENNReal.ofReal (r ^ 3 * (Real.pi * 4 / 3)) := by
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  rw [hrew]
  have hle : r ^ 3 * (Real.pi * 4 / 3) ≤ 10 * r ^ 3 := by
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
    have hpi : Real.pi * 4 / 3 ≤ 10 := by nlinarith [Real.pi_le_four]
    nlinarith
  calc (ENNReal.ofReal (r ^ 3 * (Real.pi * 4 / 3))).toReal
      ≤ (ENNReal.ofReal (10 * r ^ 3)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hle)
    _ = 10 * r ^ 3 := ENNReal.toReal_ofReal (by positivity)

lemma tube_volume_real_le (W : Pos) {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) :
    volume.real {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • W‖ ≤ R}
      ≤ 200 * R ^ 2 * (R + T * ‖W‖) := by
  by_cases hW : W = 0
  · subst hW
    have hset : {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • (0 : Pos)‖ ≤ R}
        ⊆ Metric.closedBall (0 : Pos) R := by
      intro Y hY
      obtain ⟨τ, hτ, hnorm⟩ := hY
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
    calc volume.real {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • (0 : Pos)‖ ≤ R}
        ≤ volume.real (Metric.closedBall (0 : Pos) R) :=
          measureReal_mono hset (measure_closedBall_lt_top (μ := (volume : Measure Pos))
            (x := (0 : Pos)) (r := R)).ne
      _ ≤ 10 * R ^ 3 := closedBall_volume_real_le 0 hR.le
      _ ≤ 200 * R ^ 2 * (R + T * ‖(0 : Pos)‖) := by
          simp only [norm_zero, mul_zero, add_zero]
          have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
          have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR.le 3
          nlinarith [mul_nonneg hR2 hR.le]
  · have hWnorm : 0 < ‖W‖ := norm_pos_iff.mpr hW
    set N : ℕ := Nat.ceil (2 * T * ‖W‖ / R)
    let τk : Fin (N + 1) → ℝ := fun k => -T + ((k : ℕ) : ℝ) * (R / ‖W‖)
    let balls : Fin (N + 1) → Set Pos := fun k => Metric.closedBall (-(τk k) • W) (2 * R)
    have hcover : {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • W‖ ≤ R} ⊆ ⋃ k, balls k := by
      intro Y hY
      obtain ⟨τ, hτ, hnorm⟩ := hY
      have hτhi : τ ≤ T := hτ.2
      have hs0 : 0 ≤ (τ + T) * ‖W‖ / R := by
        apply div_nonneg
        · exact mul_nonneg (by linarith [hτ.1]) hWnorm.le
        · exact hR.le
      have hsN : (τ + T) * ‖W‖ / R ≤ (N : ℝ) := by
        have htarget : (τ + T) * ‖W‖ / R ≤ 2 * T * ‖W‖ / R := by
          apply div_le_div_of_nonneg_right _ hR.le
          nlinarith [hτhi, hWnorm.le]
        exact le_trans htarget (Nat.le_ceil _)
      set k : ℕ := Nat.ceil ((τ + T) * ‖W‖ / R)
      have hk_le : k ≤ N := Nat.ceil_le.mpr hsN
      have hk_ge_s : (τ + T) * ‖W‖ / R ≤ (k : ℝ) := Nat.le_ceil _
      have hk_le_s1 : (k : ℝ) ≤ (τ + T) * ‖W‖ / R + 1 :=
        le_of_lt (Nat.ceil_lt_add_one hs0)
      have hklt : k < N + 1 := Nat.lt_succ_of_le hk_le
      have hdiff : τk ⟨k, hklt⟩ - τ
          = ((k : ℝ) - (τ + T) * ‖W‖ / R) * (R / ‖W‖) := by
        simp only [τk]
        field_simp [hR.ne', hWnorm.ne']
        ring
      have hkdiff_abs : |τk ⟨k, hklt⟩ - τ| ≤ R / ‖W‖ := by
        rw [hdiff, abs_mul]
        have habs : |(k : ℝ) - (τ + T) * ‖W‖ / R| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        have hpos : 0 ≤ R / ‖W‖ := by positivity
        calc |(k : ℝ) - (τ + T) * ‖W‖ / R| * |R / ‖W‖|
            ≤ 1 * |R / ‖W‖| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = R / ‖W‖ := by rw [abs_of_nonneg hpos, one_mul]
      have hmem : Y ∈ balls ⟨k, hklt⟩ := by
        dsimp only [balls]
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdist : Y - (-τk ⟨k, hklt⟩ • W) = Y + τk ⟨k, hklt⟩ • W := by
          rw [neg_smul]
          abel
        rw [hdist]
        have hsplit : Y + τk ⟨k, hklt⟩ • W =
            (Y + τ • W) + (τk ⟨k, hklt⟩ - τ) • W := by
          rw [sub_smul]
          abel
        rw [hsplit]
        calc ‖(Y + τ • W) + (τk ⟨k, hklt⟩ - τ) • W‖
            ≤ ‖Y + τ • W‖ + ‖(τk ⟨k, hklt⟩ - τ) • W‖ := norm_add_le _ _
          _ ≤ R + |τk ⟨k, hklt⟩ - τ| * ‖W‖ := by
              have h1 : ‖(τk ⟨k, hklt⟩ - τ) • W‖ = |τk ⟨k, hklt⟩ - τ| * ‖W‖ := by
                rw [norm_smul, Real.norm_eq_abs]
              rw [h1]
              linarith [hnorm]
          _ ≤ R + (R / ‖W‖) * ‖W‖ := by
              have hm : |τk ⟨k, hklt⟩ - τ| * ‖W‖ ≤ (R / ‖W‖) * ‖W‖ :=
                mul_le_mul_of_nonneg_right hkdiff_abs hWnorm.le
              linarith [hm]
          _ = 2 * R := by
              field_simp [hWnorm.ne']
              ring
      exact Set.mem_iUnion.mpr ⟨⟨k, hklt⟩, hmem⟩
    have hfinite : volume (⋃ k, balls k) ≠ ⊤ := by
      let Bbig : ℝ := T * ‖W‖ + (N : ℝ) * R + 2 * R
      have hsub : (⋃ k, balls k) ⊆ Metric.closedBall (0 : Pos) Bbig := by
        intro Y hY
        rw [Set.mem_iUnion] at hY
        obtain ⟨k, hk⟩ := hY
        dsimp only [balls] at hk
        rw [Metric.mem_closedBall, dist_eq_norm] at hk
        have hk' : ‖Y + τk k • W‖ ≤ 2 * R := by
          have hdist : Y - (-τk k • W) = Y + τk k • W := by
            rw [neg_smul]
            abel
          simpa [hdist] using hk
        rw [Metric.mem_closedBall, dist_zero_right]
        have hτk : |τk k| ≤ T + (k : ℕ) * (R / ‖W‖) := by
          dsimp only [τk]
          calc |-T + ((k : ℕ) : ℝ) * (R / ‖W‖)|
              ≤ |-T| + |((k : ℕ) : ℝ) * (R / ‖W‖)| := abs_add_le _ _
            _ = T + (k : ℕ) * (R / ‖W‖) := by
                rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ T),
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR.le hWnorm.le))]
        have hYeq : Y = (-(τk k) • W) + (Y + τk k • W) := by
          rw [neg_smul]
          abel
        calc ‖Y‖ = ‖(-(τk k) • W) + (Y + τk k • W)‖ := congrArg norm hYeq
          _ ≤ ‖-(τk k) • W‖ + ‖Y + τk k • W‖ := norm_add_le _ _
          _ ≤ |τk k| * ‖W‖ + 2 * R := by
              have h1 : ‖-(τk k) • W‖ = |τk k| * ‖W‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_neg]
              rw [h1]
              linarith [hk']
          _ ≤ (T + (k : ℕ) * (R / ‖W‖)) * ‖W‖ + 2 * R := by
              have hm := mul_le_mul_of_nonneg_right hτk hWnorm.le
              linarith
          _ ≤ (T + (N : ℝ) * (R / ‖W‖)) * ‖W‖ + 2 * R := by
              have hkN : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
              have hdiv : 0 ≤ R / ‖W‖ := div_nonneg hR.le hWnorm.le
              have hmul : ((k : ℕ) : ℝ) * (R / ‖W‖) ≤ (N : ℝ) * (R / ‖W‖) :=
                mul_le_mul_of_nonneg_right hkN hdiv
              have hsum : T + (k : ℕ) * (R / ‖W‖) ≤ T + (N : ℝ) * (R / ‖W‖) := by
                linarith
              linarith [mul_le_mul_of_nonneg_right hsum hWnorm.le]
          _ = Bbig := by
              dsimp only [Bbig]
              field_simp [hWnorm.ne']
      exact ne_top_of_le_ne_top
        (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := (0 : Pos)) (r := Bbig)).ne
        (measure_mono hsub)
    calc volume.real {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • W‖ ≤ R}
        ≤ volume.real (⋃ k, balls k) := measureReal_mono hcover hfinite
      _ ≤ ∑ k : Fin (N + 1), volume.real (balls k) := measureReal_iUnion_fintype_le balls
      _ ≤ ∑ k : Fin (N + 1), 10 * (2 * R) ^ 3 := by
          apply Finset.sum_le_sum
          intro k _
          exact closedBall_volume_real_le _ (by positivity)
      _ = ((N : ℝ) + 1) * (10 * (2 * R) ^ 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (2 * T * ‖W‖ / R + 2) * (10 * (2 * R) ^ 3) := by
          have hx0 : 0 ≤ 2 * T * ‖W‖ / R := by positivity
          have hNle : (N : ℝ) < 2 * T * ‖W‖ / R + 1 := by
            simpa [N] using Nat.ceil_lt_add_one hx0
          have hNle' : (N : ℝ) + 1 ≤ 2 * T * ‖W‖ / R + 2 := by linarith
          exact mul_le_mul_of_nonneg_right hNle' (by positivity)
      _ ≤ 200 * R ^ 2 * (R + T * ‖W‖) := by
          have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
          have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR.le 3
          have hTW : 0 ≤ T * ‖W‖ := mul_nonneg hT hWnorm.le
          have h1 : (2 * T * ‖W‖ / R) * (10 * (2 * R) ^ 3) = 160 * (T * ‖W‖) * R ^ 2 := by
            field_simp [hR.ne']
            ring
          have h2 : 2 * (10 * (2 * R) ^ 3) = 160 * R ^ 3 := by ring
          have hsum : (2 * T * ‖W‖ / R + 2) * (10 * (2 * R) ^ 3)
              = 160 * (T * ‖W‖) * R ^ 2 + 160 * R ^ 3 := by
            rw [add_mul, h1, h2]
          rw [hsum]
          have h3 : 200 * R ^ 2 * (R + T * ‖W‖) = 200 * R ^ 3 + 200 * (T * ‖W‖) * R ^ 2 := by ring
          rw [h3]
          nlinarith [mul_nonneg hR2 hTW, hR3]

lemma exists_phase_density_decay {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |f t z| ≤ Cf * (1 + ‖z.2‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf.toBaseProfile.schwartz.bound 0 8
  refine ⟨Cf, hCf0, ?_⟩
  intro t ht z
  have h := hCf t ht z
  rw [norm_iteratedFDeriv_zero] at h
  have hbr : 0 < japaneseBracket z := japaneseBracket_pos z
  have hpos : 0 < 1 + ‖z.2‖ ^ 2 := by positivity
  have hsq : (1 + ‖z.2‖ ^ 2) ^ 4 ≤ japaneseBracket z ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]
    have hj := japaneseBracket_sq z
    have h1 : 1 + ‖z.2‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
      rw [hj]
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖z.1‖]
    exact pow_le_pow_left₀ hpos.le h1 4
  have hle : (1 + ‖z.2‖ ^ 2) ^ 4 * ‖f t z‖ ≤ Cf := by
    have := mul_le_mul_of_nonneg_right hsq (norm_nonneg (f t z))
    exact this.trans h
  have h4pos : (0 : ℝ) < (1 + ‖z.2‖ ^ 2) ^ 4 := pow_pos hpos 4
  have habs : |f t z| ≤ Cf / (1 + ‖z.2‖ ^ 2) ^ 4 := by
    rw [le_div_iff₀ h4pos]
    simpa [Real.norm_eq_abs, mul_comm] using hle
  calc |f t z| ≤ Cf / (1 + ‖z.2‖ ^ 2) ^ 4 := habs
    _ = Cf * (1 + ‖z.2‖ ^ 2) ^ (-4 : ℝ) := by
        rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, div_eq_mul_inv]


lemma switchMinimum_nonneg (row : ScalesRow) (N : ℕ) (Y W : Pos) :
    0 ≤ switchMinimum row N Y W := by
  unfold switchMinimum switchQuadratic
  apply add_nonneg
  · apply div_nonneg
    · exact sq_nonneg _
    · exact sq_nonneg _
  · apply div_nonneg
    · exact sq_nonneg _
    · exact sq_nonneg _

lemma signB_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signB row N :=
  lengthScale_pos (row.b : ℝ) hN

lemma signm_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signm row N :=
  lengthScale_pos (row.m : ℝ) hN

lemma predictionP_one_le {row : ScalesRow} (hrow : IsSignScaleRow row) :
    1 ≤ predictionP row := by
  rcases hrow with rfl | rfl <;>
    unfold predictionP <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionP_pos {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 < predictionP row := lt_of_lt_of_le zero_lt_one (predictionP_one_le hrow)

lemma predictionP_two_mul_lt_three {row : ScalesRow} (hrow : IsSignScaleRow row) :
    2 * predictionP row < 3 := by
  rcases hrow with rfl | rfl <;>
    unfold predictionP <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionTheta_le_one {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    predictionTheta row N (signB row N) ≤ 1 := by
  unfold predictionTheta
  apply Real.rpow_le_one
  · exact div_nonneg (signB_pos row hN).le (signH_pos row hN).le
  · rw [div_le_one (signH_pos row hN)]
    have hexp : -(row.b : ℝ) ≤ -(row.h : ℝ) := by
      have hbh : (row.h : ℝ) ≤ (row.b : ℝ) := by
        rcases hrow with rfl | rfl <;>
          norm_num [scalesRowSubcritical, scalesRowCoulomb]
      linarith
    unfold signB signH lengthScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp
  · have hp : 0 < predictionP row := predictionP_pos hrow
    positivity

lemma predictionTheta_le_predictionRho {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (W : Pos) :
    predictionTheta row N (signB row N) ≤ predictionRho row N (signB row N) W := by
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN hbpos
  have hθ1 : predictionTheta row N (signB row N) ≤ 1 :=
    predictionTheta_le_one hrow hN
  unfold predictionRho
  rw [Real.le_sqrt (le_of_lt hθpos) (by positivity)]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖W‖ ^ 2)]
  have hθsq : predictionTheta row N (signB row N) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (predictionTheta row N (signB row N)), hθpos, hθ1]
  have hU : 0 ≤ ‖W‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hθsq hU]

lemma signB_mul_theta_rpow_neg_le_signm {row : ScalesRow}
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signB row N * (predictionTheta row N (signB row N)) ^ (-predictionP row) ≤
      signm row N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  set p := predictionP row
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (predictionP_one_le hrow)
  have hpne : 1 + p ≠ 0 := by linarith
  have hθ_eq : predictionTheta row N (signB row N) =
      (N : ℝ) ^ (((row.h : ℝ) - (row.b : ℝ)) / (1 + p)) := by
    unfold predictionTheta signB signH lengthScale
    have hratio : (N : ℝ) ^ (-(row.b : ℝ)) / (N : ℝ) ^ (-(row.h : ℝ)) =
        (N : ℝ) ^ (-(row.b : ℝ) - -(row.h : ℝ)) := by
      rw [Real.rpow_sub hNpos]
    rw [hratio]
    calc ((N : ℝ) ^ (-(row.b : ℝ) - -(row.h : ℝ))) ^ (1 / (1 + p))
        = (N : ℝ) ^ ((-(row.b : ℝ) - -(row.h : ℝ)) * (1 / (1 + p))) :=
          (Real.rpow_mul hNpos.le _ _).symm
      _ = (N : ℝ) ^ (((row.h : ℝ) - (row.b : ℝ)) / (1 + p)) := by
          congr 1
          field_simp [hpne]
          ring
  have hθpow : (predictionTheta row N (signB row N)) ^ (-p) =
      (N : ℝ) ^ ((-p) * (((row.h : ℝ) - (row.b : ℝ)) / (1 + p))) := by
    rw [hθ_eq, ← Real.rpow_mul hNpos.le]
    congr 1
    ring
  have hineq : (row.m : ℝ) ≤ ((row.b : ℝ) + p * (row.h : ℝ)) / (1 + p) := by
    rcases hrow with rfl | rfl <;>
      simp [p, predictionP, scalesRowSubcritical, scalesRowCoulomb] <;> norm_num
  have hexp : -(row.b : ℝ) + (-p) * (((row.h : ℝ) - (row.b : ℝ)) / (1 + p)) ≤
      -(row.m : ℝ) := by
    have h' : ((row.b : ℝ) + p * (row.h : ℝ)) / (1 + p) =
        -( -(row.b : ℝ) + (-p) * (((row.h : ℝ) - (row.b : ℝ)) / (1 + p))) := by
      field_simp [hpne]
      ring
    linarith
  calc signB row N * (predictionTheta row N (signB row N)) ^ (-predictionP row)
      = (N : ℝ) ^ (-(row.b : ℝ)) *
          (N : ℝ) ^ ((-p) * (((row.h : ℝ) - (row.b : ℝ)) / (1 + p))) := by
          change signB row N * (predictionTheta row N (signB row N)) ^ (-p) = _
          rw [hθpow]
          unfold signB lengthScale
          rfl
    _ = (N : ℝ) ^ (-(row.b : ℝ) + (-p) * (((row.h : ℝ) - (row.b : ℝ)) / (1 + p))) := by
          rw [Real.rpow_add hNpos]
    _ ≤ (N : ℝ) ^ (-(row.m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    _ = signm row N := rfl

lemma predictionRadius_le_signm {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (W : Pos) :
    predictionRadius row N (signB row N) W ≤ signm row N := by
  unfold predictionRadius
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN hbpos
  have hρge := predictionTheta_le_predictionRho hrow hN W
  have hp : 0 < predictionP row := predictionP_pos hrow
  have hpow : (predictionRho row N (signB row N) W) ^ (-predictionP row) ≤
      (predictionTheta row N (signB row N)) ^ (-predictionP row) :=
    Real.rpow_le_rpow_of_nonpos hθpos hρge (by linarith)
  calc signB row N * (predictionRho row N (signB row N) W) ^ (-predictionP row)
      ≤ signB row N * (predictionTheta row N (signB row N)) ^ (-predictionP row) :=
        mul_le_mul_of_nonneg_left hpow hbpos.le
    _ ≤ signm row N := signB_mul_theta_rpow_neg_le_signm hrow hN

lemma continuous_switchMinimum (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (fun p : Phase × Phase =>
      switchMinimum row N (position p.1 - position p.2) (velocity p.1 - velocity p.2)) := by
  have hθpos : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN (signB_pos row hN)
  have hBcont : Continuous (fun W : Pos => predictionRadius row N (signB row N) W) :=
    (contDiff_predictionRadius row N (signB row N) hθpos).continuous
  have hBpos : ∀ W : Pos, 0 < predictionRadius row N (signB row N) W :=
    fun W => predictionRadius_pos row hN (signB_pos row hN) W
  have hmpos : 0 < signm row N := signm_pos row hN
  have hposc : Continuous (fun z : Phase => position z) := continuous_fst
  have hvelc : Continuous (fun z : Phase => velocity z) := continuous_snd
  have hY : Continuous (fun p : Phase × Phase => position p.1 - position p.2) :=
    (hposc.comp continuous_fst).sub (hposc.comp continuous_snd)
  have hW : Continuous (fun p : Phase × Phase => velocity p.1 - velocity p.2) :=
    (hvelc.comp continuous_fst).sub (hvelc.comp continuous_snd)
  have hWnorm : Continuous (fun p : Phase × Phase => ‖velocity p.1 - velocity p.2‖) := hW.norm
  have hB : Continuous (fun p : Phase × Phase =>
      predictionRadius row N (signB row N) (velocity p.1 - velocity p.2)) := hBcont.comp hW
  have hden : Continuous (fun p : Phase × Phase =>
      ‖velocity p.1 - velocity p.2‖ ^ 2 +
        predictionRadius row N (signB row N) (velocity p.1 - velocity p.2) ^ 2 / signm row N ^ 2) := by
    refine (hWnorm.pow 2).add ((hB.pow 2).div_const _)
  have hdenpos : ∀ p : Phase × Phase,
      0 < ‖velocity p.1 - velocity p.2‖ ^ 2 +
        predictionRadius row N (signB row N) (velocity p.1 - velocity p.2) ^ 2 / signm row N ^ 2 := by
    intro p
    have hb := hBpos (velocity p.1 - velocity p.2)
    have h1 : 0 < predictionRadius row N (signB row N) (velocity p.1 - velocity p.2) ^ 2 / signm row N ^ 2 :=
      div_pos (sq_pos_of_ne_zero hb.ne') (sq_pos_of_ne_zero hmpos.ne')
    have h2 : 0 ≤ ‖velocity p.1 - velocity p.2‖ ^ 2 := sq_nonneg _
    linarith
  have hinner : Continuous (fun p : Phase × Phase =>
      ⟪position p.1 - position p.2, velocity p.1 - velocity p.2⟫_ℝ) := hY.inner hW
  have hτ : Continuous (fun p : Phase × Phase =>
      switchMinimizer row N (position p.1 - position p.2) (velocity p.1 - velocity p.2)) := by
    unfold switchMinimizer
    exact hinner.neg.div hden (fun p => (hdenpos p).ne')
  unfold switchMinimum switchQuadratic
  have hYadd : Continuous (fun p : Phase × Phase =>
      position p.1 - position p.2 +
        switchMinimizer row N (position p.1 - position p.2) (velocity p.1 - velocity p.2) •
          (velocity p.1 - velocity p.2)) := hY.add (hτ.smul hW)
  have hterm1 : Continuous (fun p : Phase × Phase =>
      ‖position p.1 - position p.2 +
        switchMinimizer row N (position p.1 - position p.2) (velocity p.1 - velocity p.2) •
          (velocity p.1 - velocity p.2)‖ ^ 2 /
        predictionRadius row N (signB row N) (velocity p.1 - velocity p.2) ^ 2) := by
    refine (hYadd.norm.pow 2).div (hB.pow 2) (fun p => (pow_pos (hBpos _) 2).ne')
  have hterm2 : Continuous (fun p : Phase × Phase =>
      switchMinimizer row N (position p.1 - position p.2) (velocity p.1 - velocity p.2) ^ 2 /
        signm row N ^ 2) := (hτ.pow 2).div_const _
  exact hterm1.add hterm2

lemma measurable_switchS (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : Phase × Phase => switchS row N p.1 p.2) := by
  unfold switchS
  have hcont : Continuous (fun p : Phase × Phase =>
      switchMinimum row N (position p.1 - position p.2) (velocity p.1 - velocity p.2)) :=
    continuous_switchMinimum row hN
  exact Measurable.ite (measurableSet_le hcont.measurable measurable_const)
    measurable_const measurable_const

lemma switchMinimum_le_eight_geometry {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    {Y W : Pos} (h : switchMinimum row N Y W ≤ 8) :
    |switchMinimizer row N Y W| ≤ 3 * signm row N ∧
      ‖Y + switchMinimizer row N Y W • W‖ ≤
        3 * predictionRadius row N (signB row N) W := by
  have hbpos : 0 < signB row N := signB_pos row hN
  have hmpos : 0 < signm row N := signm_pos row hN
  have hBpos : 0 < predictionRadius row N (signB row N) W :=
    predictionRadius_pos row hN hbpos W
  have hquad : ‖Y + switchMinimizer row N Y W • W‖ ^ 2 /
        predictionRadius row N (signB row N) W ^ 2 +
      switchMinimizer row N Y W ^ 2 / signm row N ^ 2 ≤ 8 := by
    simpa only [switchMinimum, switchQuadratic] using h
  have hterm2_nonneg : 0 ≤ switchMinimizer row N Y W ^ 2 / signm row N ^ 2 := by positivity
  have hterm1_nonneg : 0 ≤ ‖Y + switchMinimizer row N Y W • W‖ ^ 2 /
      predictionRadius row N (signB row N) W ^ 2 := by positivity
  have h1 : ‖Y + switchMinimizer row N Y W • W‖ ^ 2 /
      predictionRadius row N (signB row N) W ^ 2 ≤ 8 := by linarith
  have h2 : switchMinimizer row N Y W ^ 2 / signm row N ^ 2 ≤ 8 := by linarith
  constructor
  · have hτ2 : switchMinimizer row N Y W ^ 2 ≤ 8 * signm row N ^ 2 := by
      rw [div_le_iff₀ (pow_pos hmpos 2)] at h2
      exact h2
    have hτ2' : switchMinimizer row N Y W ^ 2 ≤ (3 * signm row N) ^ 2 := by
      nlinarith [sq_nonneg (signm row N)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (switchMinimizer row N Y W),
      sq_nonneg (3 * signm row N), sq_nonneg (switchMinimizer row N Y W + 3 * signm row N),
      sq_nonneg (switchMinimizer row N Y W - 3 * signm row N)]
  · have hB2 : ‖Y + switchMinimizer row N Y W • W‖ ^ 2 ≤
        8 * predictionRadius row N (signB row N) W ^ 2 := by
      rw [div_le_iff₀ (pow_pos hBpos 2)] at h1
      exact h1
    have hB2' : ‖Y + switchMinimizer row N Y W • W‖ ^ 2 ≤
        (3 * predictionRadius row N (signB row N) W) ^ 2 := by
      nlinarith [sq_nonneg (predictionRadius row N (signB row N) W)]
    by_contra hc
    push_neg at hc
    have hpos : 0 < 3 * predictionRadius row N (signB row N) W := by positivity
    have : (3 * predictionRadius row N (signB row N) W) ^ 2 <
        ‖Y + switchMinimizer row N Y W • W‖ ^ 2 := by nlinarith
    linarith

lemma abs_switchC_le_switchS {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (zi zk : Phase) :
    |switchC χ row N zi zk| ≤ switchS row N zi zk := by
  unfold switchC switchS
  set m := switchMinimum row N (position zi - position zk) (velocity zi - velocity zk)
  have hm0 : 0 ≤ m := switchMinimum_nonneg row N _ _
  split_ifs with h
  · have harg : 0 ≤ (1 / 4 : ℝ) * m := by positivity
    have hle := (smoothCutoff_nonneg_le_one hχ harg).2
    have hnn := (smoothCutoff_nonneg_le_one hχ harg).1
    exact abs_le.mpr ⟨by linarith, hle⟩
  · have hm8 : 8 < m := lt_of_not_ge h
    have harg : 2 ≤ (1 / 4 : ℝ) * m := by linarith
    rw [hχ.eq_zero _ harg, abs_zero]



end RieszChaos
