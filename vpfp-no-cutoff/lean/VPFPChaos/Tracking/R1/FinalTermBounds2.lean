module

public import VPFPChaos.Tracking.R1.FinalTermBounds1

/-!
# Block R1: bounds for the Lipschitz averaging and geometric force errors

This file supplies the remaining two averaged `ℓ^p` bounds: the Lipschitz
averaging error of the reference field against the adapted mollifier, and the
geometric part of the comparison between the empirical force and the averaged
force.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- Elementary absorption: two weighted terms with coefficients at most `K`
are bounded by `K` times the sum. -/
lemma trkR1_add_mul_le {X Y : ℝ≥0∞} {a b K : ℝ} (haK : a ≤ K) (hbK : b ≤ K) :
    ENNReal.ofReal a * X + ENNReal.ofReal b * Y ≤
      ENNReal.ofReal K * (X + Y) := by
  rw [mul_add]
  exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal haK) le_rfl)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hbK) le_rfl)

/-- Elementary absorption after a factor `2`. -/
lemma trkR1_two_mul_add_le {X Y : ℝ≥0∞} {a b K : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haK : 2 * a ≤ K) (hbK : 2 * b ≤ K) :
    2 * (ENNReal.ofReal a * X + ENNReal.ofReal b * Y) ≤
      ENNReal.ofReal K * (X + Y) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h2a : (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
    rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2b : (2 : ℝ≥0∞) * ENNReal.ofReal b = ENNReal.ofReal (2 * b) := by
    rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * (ENNReal.ofReal a * X + ENNReal.ofReal b * Y)
      = 2 * (ENNReal.ofReal a * X) + 2 * (ENNReal.ofReal b * Y) :=
        mul_add (2 : ℝ≥0∞) _ _
    _ = ((2 : ℝ≥0∞) * ENNReal.ofReal a) * X +
          ((2 : ℝ≥0∞) * ENNReal.ofReal b) * Y := by
        rw [mul_assoc, mul_assoc]
    _ = ENNReal.ofReal (2 * a) * X + ENNReal.ofReal (2 * b) * Y := by
        rw [h2a, h2b]
    _ ≤ ENNReal.ofReal K * (X + Y) := trkR1_add_mul_le haK hbK

/-- Normalized `ℓ^p` bound for the uniform mollification defect term. -/
lemma trkR1_avgNorm_KD_term_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {D : ℝ} (hD0 : 0 ≤ D) {p : ℝ} (hp1 : 1 < p) {N : ℕ}
    (hN : 1 ≤ N) (X Y : Fin N → Pos) (E : Pos → Pos) (ρ : Measure Pos)
    (hρ : IsProbabilityMeasure ρ)
    (hEmeas : AEStronglyMeasurable E (volume : Measure Pos))
    (hEdef : ∀ x : Pos,
      ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x‖ ≤ D * trkR1Ell N) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)‖) ≤
        ENNReal.ofReal D *
          ENNReal.ofReal (trkR1Ell N *
            (1 + trkR1U M (trkR1Ell N) N X +
              trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hKmeas := trkR1_convMeasure_aestronglyMeasurable hφ hN ρ hρ
  have hKDmeas : AEStronglyMeasurable
      (fun x : Pos => trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)
      (volume : Measure Pos) := hKmeas.sub hEmeas
  have hB_nonneg : 0 ≤ D * trkR1Ell N := mul_nonneg hD0 hellpos.le
  have hbound : ∀ i : Fin N,
      ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)‖ ≤
        ENNReal.ofReal (D * trkR1Ell N) := by
    intro i
    exact trkR1_mollify_norm_integral_le hφ hN X i hKDmeas (B := D * trkR1Ell N)
      hB_nonneg (fun x _ => hEdef x)
  have havg : avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)‖) ≤
      avgNorm p (fun _ : Fin N => ENNReal.ofReal (D * trkR1Ell N)) :=
    trkR1_avgNorm_mono hp0 hbound
  rw [trkR1_avgNorm_const hN hp0 hB_nonneg] at havg
  have hS1 := trkR1_one_le_scaledU hM hN X Y hp0
  have hTl_ge : ENNReal.ofReal (trkR1Ell N) ≤
      ENNReal.ofReal (trkR1Ell N *
        (1 + trkR1U M (trkR1Ell N) N X +
          trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc trkR1Ell N = trkR1Ell N * 1 := (mul_one _).symm
      _ ≤ trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N X +
            trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ) :=
          mul_le_mul_of_nonneg_left hS1 hellpos.le
  calc avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)‖)
      ≤ ENNReal.ofReal (D * trkR1Ell N) := havg
    _ = ENNReal.ofReal D * ENNReal.ofReal (trkR1Ell N) :=
        ENNReal.ofReal_mul hD0
    _ ≤ ENNReal.ofReal D *
          ENNReal.ofReal (trkR1Ell N *
            (1 + trkR1U M (trkR1Ell N) N X +
              trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) :=
        mul_le_mul' le_rfl hTl_ge

/-- The Lipschitz averaging error term in `eq:sample`. -/
lemma trkR1_avgNorm_E_term_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {D : ℝ} (hD0 : 0 ≤ D) {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 3 / 2) {N : ℕ} (hN : 1 ≤ N) (X Y : Fin N → Pos) (E : Pos → Pos)
    (hElip : ∀ x y : Pos, ‖E x - E y‖ ≤ D * ‖x - y‖) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (E x - E (Y i))‖) ≤
        ENNReal.ofReal (4 * D + 2) *
          (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
            ENNReal.ofReal (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_le2 : p ≤ 2 := by linarith
  have hEcont : Continuous E := trkR1_continuous_of_lipschitz hD0 hElip
  have hEmeas : AEStronglyMeasurable E (volume : Measure Pos) :=
    hEcont.aestronglyMeasurable
  let S : ℝ := (1 + trkR1U M (trkR1Ell N) N X +
      trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)
  let Tl : ℝ≥0∞ := ENNReal.ofReal (trkR1Ell N * S)
  let Tdiff : ℝ≥0∞ := avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖)
  have hS_ge_one : 1 ≤ S := trkR1_one_le_scaledU hM hN X Y hp0
  have hbound_i : ∀ i : Fin N,
      ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (E x - E (Y i))‖ ≤
        ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8 +
          ‖X i - Y i‖)) := by
    intro i
    have hai : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      have := trkR1_radius_pos (M := M) hN X i
      linarith
    have hEFmeas : AEStronglyMeasurable (fun x : Pos => E x - E (Y i))
        (volume : Measure Pos) :=
      (hEcont.sub continuous_const).aestronglyMeasurable
    have hr8 : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
      have := trkR1_radius_pos (M := M) hN X i
      positivity
    have hB_nonneg : 0 ≤ D * (trkR1Radius M (trkR1Ell N) N X i / 8 + ‖X i - Y i‖) :=
      mul_nonneg hD0 (add_nonneg hr8 (norm_nonneg _))
    refine trkR1_mollify_norm_integral_le hφ hN X i hEFmeas hB_nonneg ?_
    intro x hx
    have hsupp : ‖x - X i‖ ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
      have h := trkR1_mollify_support_half hφ hai hx
      linarith
    have htri : ‖E x - E (Y i)‖ ≤
        ‖E x - E (X i)‖ + ‖E (X i) - E (Y i)‖ := by
      simpa [dist_eq_norm] using dist_triangle (E x) (E (X i)) (E (Y i))
    calc ‖E x - E (Y i)‖
        ≤ ‖E x - E (X i)‖ + ‖E (X i) - E (Y i)‖ := htri
      _ ≤ D * ‖x - X i‖ + D * ‖X i - Y i‖ := add_le_add (hElip _ _) (hElip _ _)
      _ ≤ D * (trkR1Radius M (trkR1Ell N) N X i / 8) + D * ‖X i - Y i‖ := by
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left hsupp hD0
      _ = D * (trkR1Radius M (trkR1Ell N) N X i / 8 + ‖X i - Y i‖) := by ring
  have hsum_pt : ∀ i : Fin N,
      ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8 +
        ‖X i - Y i‖)) =
      ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8)) +
        ENNReal.ofReal (D * ‖X i - Y i‖) := by
    intro i
    have hr8 : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
      have := trkR1_radius_pos (M := M) hN X i
      positivity
    rw [← ENNReal.ofReal_add (mul_nonneg hD0 hr8) (mul_nonneg hD0 (norm_nonneg _))]
    congr 1
    ring
  have havg1 : avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (E x - E (Y i))‖) ≤
      avgNorm p (fun i : Fin N => ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8)) +
        ENNReal.ofReal (D * ‖X i - Y i‖)) := by
    refine trkR1_avgNorm_mono hp0 fun i => ?_
    refine le_trans (hbound_i i) ?_
    rw [hsum_pt i]
  have havg2 := trkR1_avgNorm_add_le (N := N) (p := p) hp1.le
    (fun i : Fin N => ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8)))
    (fun i : Fin N => ENNReal.ofReal (D * ‖X i - Y i‖))
  have hrad := trkR1_radius_scale_rpow_le (M := M) hM hN X hp1.le hp_le2
  have hr_nonneg : ∀ i : Fin N, 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
    intro i
    have := trkR1_radius_pos (M := M) hN X i
    positivity
  have hfirst_eq : avgNorm p (fun i : Fin N =>
      ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8))) =
      ENNReal.ofReal D *
        avgNorm p (fun i : Fin N =>
          ENNReal.ofReal (trkR1Radius M (trkR1Ell N) N X i / 8)) :=
    trkR1_avgNorm_ofReal_mul_const hN hp0 hD0 _ hr_nonneg
  have hrad_avg : avgNorm p (fun i : Fin N =>
      ENNReal.ofReal (trkR1Radius M (trkR1Ell N) N X i / 8)) ≤
      ENNReal.ofReal (trkR1Ell N / 8 * (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ)) := by
    rw [trkR1_avgNorm_ofReal hN hp0.le _ hr_nonneg]
    exact ENNReal.ofReal_le_ofReal hrad
  have hUX_nonneg := trkR1_U_nonneg hM hN X
  have hUY_nonneg := trkR1_U_nonneg hM hN Y
  have hUX_le_sum : trkR1U M (trkR1Ell N) N X ≤
      1 + trkR1U M (trkR1Ell N) N X + trkR1U M (trkR1Ell N) N Y := by linarith
  have hUX_root_le : (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ) ≤ S :=
    Real.rpow_le_rpow hUX_nonneg hUX_le_sum (by positivity)
  have hfirst_le : ENNReal.ofReal D *
      avgNorm p (fun i : Fin N =>
        ENNReal.ofReal (trkR1Radius M (trkR1Ell N) N X i / 8)) ≤
      ENNReal.ofReal (D / 8) * Tl := by
    have hleft : ENNReal.ofReal D *
        avgNorm p (fun i : Fin N =>
          ENNReal.ofReal (trkR1Radius M (trkR1Ell N) N X i / 8)) ≤
        ENNReal.ofReal D *
          ENNReal.ofReal (trkR1Ell N / 8 *
            (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ)) :=
      mul_le_mul' le_rfl hrad_avg
    have hright : ENNReal.ofReal D *
        ENNReal.ofReal (trkR1Ell N / 8 *
          (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ)) ≤
        ENNReal.ofReal (D / 8) * Tl := by
      rw [← ENNReal.ofReal_mul hD0,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ D / 8)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [S]
      calc D * (trkR1Ell N / 8 * (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ))
          = (D / 8) * (trkR1Ell N *
              (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ)) := by ring
        _ ≤ (D / 8) * (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hUX_root_le hellpos.le
    exact le_trans hleft hright
  have hsecond_eq : avgNorm p (fun i : Fin N =>
      ENNReal.ofReal (D * ‖X i - Y i‖)) =
      ENNReal.ofReal D * Tdiff :=
    trkR1_avgNorm_ofReal_mul_const hN hp0 hD0 (fun i => ‖X i - Y i‖)
      (fun i => norm_nonneg _)
  have hsecond_le : avgNorm p (fun i : Fin N =>
      ENNReal.ofReal (D * ‖X i - Y i‖)) ≤ ENNReal.ofReal D * Tdiff := by
    rw [hsecond_eq]
  let K : ℝ := 4 * D + 2
  have hmain : avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (E x - E (Y i))‖) ≤
      2 * (ENNReal.ofReal (D / 8) * Tl + ENNReal.ofReal D * Tdiff) := by
    calc avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
          trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
            (E x - E (Y i))‖)
        ≤ avgNorm p (fun i : Fin N =>
            ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8)) +
              ENNReal.ofReal (D * ‖X i - Y i‖)) := havg1
      _ ≤ 2 * (avgNorm p (fun i : Fin N =>
              ENNReal.ofReal (D * (trkR1Radius M (trkR1Ell N) N X i / 8))) +
            avgNorm p (fun i : Fin N =>
              ENNReal.ofReal (D * ‖X i - Y i‖))) := havg2
      _ ≤ 2 * (ENNReal.ofReal (D / 8) * Tl + ENNReal.ofReal D * Tdiff) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · rw [hfirst_eq]; exact hfirst_le
          · exact hsecond_le
  have habs : 2 * (ENNReal.ofReal (D / 8) * Tl + ENNReal.ofReal D * Tdiff) ≤
      ENNReal.ofReal K * (Tdiff + Tl) := by
    have hDa : 0 ≤ D / 8 := by positivity
    have hDK1 : 2 * (D / 8) ≤ K := by dsimp [K]; linarith
    have hDK2 : 2 * D ≤ K := by dsimp [K]; linarith
    have h := trkR1_two_mul_add_le (X := Tl) (Y := Tdiff) hDa hD0
      (by simpa [mul_comm] using hDK1) hDK2
    calc 2 * (ENNReal.ofReal (D / 8) * Tl + ENNReal.ofReal D * Tdiff)
        ≤ ENNReal.ofReal K * (Tl + Tdiff) := h
      _ = ENNReal.ofReal K * (Tdiff + Tl) := by rw [add_comm]
  exact le_trans hmain habs |> fun h => by
    simpa [K, Tl, Tdiff, S] using h

/-- The geometric force error term in `eq:sample`. -/
lemma trkR1_avgNorm_forceG_term_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) (hnoColl : ∀ i j : Fin N, i ≠ j → X i ≠ X j) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖) ≤
        ENNReal.ofReal (16 * M + 2) *
          (avgNorm p (fun i : Fin N => trkR1Lambda (trkR1Ell N) N X i) +
            ENNReal.ofReal (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  let Tl : ℝ≥0∞ := ENNReal.ofReal (trkR1Ell N *
    (1 + trkR1U M (trkR1Ell N) N X +
      trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))
  let TLam : ℝ≥0∞ := avgNorm p (fun i : Fin N => trkR1Lambda (trkR1Ell N) N X i)
  have hpt : ∀ i : Fin N, ENNReal.ofReal
      ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ ≤
      trkR1Lambda (trkR1Ell N) N X i +
        ENNReal.ofReal (8 * M * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 /
          (trkR1Ell N) ^ 2) := by
    intro i
    exact trkR1_force_sub_G_norm_le hφ hM hN X hnoColl i
  have havg_mono := trkR1_avgNorm_mono hp0 hpt
  have havg_add := trkR1_avgNorm_add_le (N := N) (p := p) hp1.le
    (fun i : Fin N => trkR1Lambda (trkR1Ell N) N X i)
    (fun i : Fin N => ENNReal.ofReal (8 * M * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 /
      (trkR1Ell N) ^ 2))
  have hgeom := trkR1_avgNorm_geom_le hN hM hp1 hp2 X
  have hUX_nonneg := trkR1_U_nonneg hM hN X
  have hUY_nonneg := trkR1_U_nonneg hM hN Y
  have hUX_le_sum : trkR1U M (trkR1Ell N) N X ≤
      1 + trkR1U M (trkR1Ell N) N X + trkR1U M (trkR1Ell N) N Y := by linarith
  have hUX_root_le : (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ) ≤
      (1 + trkR1U M (trkR1Ell N) N X +
        trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ) :=
    Real.rpow_le_rpow hUX_nonneg hUX_le_sum (by positivity)
  have hgeom_le : ENNReal.ofReal (8 * M * trkR1Ell N) *
      ENNReal.ofReal ((trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ)) ≤
      ENNReal.ofReal (8 * M) * Tl := by
    have h1 : ENNReal.ofReal (8 * M * trkR1Ell N) =
        ENNReal.ofReal (8 * M) * ENNReal.ofReal (trkR1Ell N) :=
      ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * M)
    rw [h1]
    rw [mul_assoc]
    have hinner : ENNReal.ofReal (trkR1Ell N) *
        ENNReal.ofReal ((trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ)) ≤ Tl := by
      rw [← ENNReal.ofReal_mul hellpos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      show trkR1Ell N * (trkR1U M (trkR1Ell N) N X) ^ (1 / p : ℝ) ≤
        trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N X +
          trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)
      exact mul_le_mul_of_nonneg_left hUX_root_le hellpos.le
    exact mul_le_mul' le_rfl hinner
  have hmain : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖) ≤
      2 * (TLam + ENNReal.ofReal (8 * M) * Tl) := by
    calc avgNorm p (fun i : Fin N => ENNReal.ofReal
          ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖)
        ≤ avgNorm p (fun i : Fin N => trkR1Lambda (trkR1Ell N) N X i +
            ENNReal.ofReal (8 * M * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 /
              (trkR1Ell N) ^ 2)) := havg_mono
      _ ≤ 2 * (avgNorm p (fun i : Fin N => trkR1Lambda (trkR1Ell N) N X i) +
            avgNorm p (fun i : Fin N => ENNReal.ofReal
              (8 * M * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 /
                (trkR1Ell N) ^ 2))) := havg_add
      _ ≤ 2 * (TLam + ENNReal.ofReal (8 * M) * Tl) := by
          refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
          exact le_trans hgeom hgeom_le
  let K : ℝ := 16 * M + 2
  have h8M_nonneg : 0 ≤ 8 * M := by positivity
  have habs : 2 * (TLam + ENNReal.ofReal (8 * M) * Tl) ≤
      ENNReal.ofReal K * (TLam + Tl) := by
    have hK1 : 2 * 1 ≤ K := by dsimp [K]; linarith
    have hK2 : 2 * (8 * M) ≤ K := by dsimp [K]; linarith
    -- `2 * (TLam + c * Tl)` with `TLam = 1 * TLam`
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    calc 2 * (TLam + ENNReal.ofReal (8 * M) * Tl)
        = ENNReal.ofReal (2 * 1) * TLam +
            ENNReal.ofReal (2 * (8 * M)) * Tl := by
          rw [mul_add]
          congr 1
          · rw [h2]
            have h21 : ENNReal.ofReal (2 * 1) = ENNReal.ofReal 2 := by norm_num
            rw [h21]
          · rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ENNReal.ofReal (2 * 1) * TLam +
            ENNReal.ofReal (2 * (8 * M)) * Tl := rfl
      _ ≤ ENNReal.ofReal K * TLam + ENNReal.ofReal K * Tl := by
          exact add_le_add
            (mul_le_mul' (ENNReal.ofReal_le_ofReal hK1) le_rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal hK2) le_rfl)
      _ = ENNReal.ofReal K * (TLam + Tl) := by rw [mul_add]
  exact le_trans hmain (le_trans habs (le_of_eq (by dsimp [K, TLam, Tl])))

end VPFPChaos.Tracking.R1

end
