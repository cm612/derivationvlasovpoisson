module

public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.R1.ConvBound
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.R1.Density
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import VPFPChaos.Tracking.R1.SmoothYBase

/-!
# Block R1: smoothing defect of the empirical measure

The field `K * η_Y - K * (φ_ℓ * μ_Y)` is a finite sum of differences of single
mollified Coulomb fields.  This file proves that each summand is bounded by a
constant times `ℓ^{-2}`, is supported in the stopping ball of radius `r_j/2`,
and that the `L²` norm of the sum is controlled by `ℓ² U(Y)`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- `L²` bound for the smoothing defect `K * η_X - K * (φ_ℓ * μ_X)`. -/
lemma trkR1_H_L2_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos),
        (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2)) ≤
          ENNReal.ofReal (C * M * (trkR1Ell N) ^ 2 *
            trkR1U M (trkR1Ell N) N X) := by
  obtain ⟨D, hDpos, hD⟩ := trkR1_H_term_norm_bound hφ
  let C : ℝ := (4 * Real.pi / 3) * D ^ 2
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro M hM N hN X
  let ℓ : ℝ := trkR1Ell N
  let r : Fin N → ℝ := fun j => trkR1Radius M ℓ N X j
  let h : Fin N → Pos → Pos := fun j x =>
    trkR1ConvK φ (r j / 4) (x - X j) - trkR1ConvK φ ℓ (x - X j)
  let B : Fin N → Set Pos := fun j => Metric.ball (X j) (r j / 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hellpos : 0 < ℓ := by
    dsimp [ℓ, trkR1Ell]
    exact Real.rpow_pos_of_pos hNpos _
  have hripos : ∀ j, 0 < r j := fun j => by
    dsimp [r]
    exact trkR1_radius_pos (M := M) hN X j
  have hH_eq : trkR1_H φ M X = fun x : Pos =>
      (N : ℝ)⁻¹ • ∑ j : Fin N, h j x := by
    funext x
    rfl
  have hHmeas : Measurable (trkR1_H φ M X) := trkR1_H_measurable hφ hN X
  have hterm_meas : ∀ j : Fin N, Measurable (h j) := by
    intro j
    have hj : Measurable fun x : Pos => h j x := by
      dsimp [h]
      have hm1 : Measurable fun x : Pos =>
          trkR1ConvK φ (r j / 4) (x - X j) :=
        (trkR1_convK_measurable hφ (by linarith [hripos j])).comp
          (measurable_id.sub measurable_const)
      have hm2 : Measurable fun x : Pos =>
          trkR1ConvK φ ℓ (x - X j) :=
        (trkR1_convK_measurable hφ hellpos).comp (measurable_id.sub measurable_const)
      exact hm1.sub hm2
    exact hj
  have hterm_bound : ∀ j x, ‖h j x‖ ≤ D * (ℓ ^ 2)⁻¹ := by
    intro j x
    have := hD hM hN X j x
    simpa [h, r, ℓ] using this
  have hterm_zero : ∀ j x, x ∉ B j → h j x = 0 := by
    intro j x hx
    have hxge : r j / 2 ≤ ‖x - X j‖ := by
      by_contra hlt
      exact hx (by simpa [B, Metric.mem_ball, dist_eq_norm] using lt_of_not_ge hlt)
    have := trkR1_H_term_support hφ hM hN X j hxge
    simpa [h, r, ℓ] using this
  -- pointwise square bound
  have hpoint : ∀ x : Pos,
      ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2) ≤
        ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (‖h i x‖ * ‖h j x‖) := by
    intro x
    have hsum_nonneg : 0 ≤ ∑ j : Fin N, ‖h j x‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    have hnorm_le : ‖trkR1_H φ M X x‖ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖h j x‖ := by
      rw [hH_eq]
      have h1 : ‖(N : ℝ)⁻¹ • ∑ j : Fin N, h j x‖ =
          (N : ℝ)⁻¹ * ‖∑ j : Fin N, h j x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    have hsq_le : ‖trkR1_H φ M X x‖ ^ 2 ≤
        ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖h i x‖ * ‖h j x‖ := by
      have hsq1 : ‖trkR1_H φ M X x‖ ^ 2 ≤
          ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖h j x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hsq2 : ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖h j x‖) ^ 2 =
          ((N : ℝ)⁻¹) ^ 2 * (∑ j : Fin N, ‖h j x‖) ^ 2 := by ring
      have hsquare_sum : (∑ j : Fin N, ‖h j x‖) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, ‖h i x‖ * ‖h j x‖ := by
        rw [pow_two, Finset.sum_mul_sum]
      rw [hsq2, hsquare_sum] at hsq1
      exact hsq1
    calc ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2)
        ≤ ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2 *
            ∑ i : Fin N, ∑ j : Fin N, ‖h i x‖ * ‖h j x‖) :=
          ENNReal.ofReal_le_ofReal hsq_le
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ENNReal.ofReal (∑ i : Fin N, ∑ j : Fin N, ‖h i x‖ * ‖h j x‖) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (‖h i x‖ * ‖h j x‖) := by
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
            Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
            mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  -- bound one pair integral by the indicator of the intersection of stopping balls
  have hpair_bound : ∀ i j : Fin N,
      (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖)) ≤
        ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) * (volume : Measure Pos) (B i ∩ B j) := by
    intro i j
    let S : Set Pos := B i ∩ B j
    have hSmeas : MeasurableSet S := (measurableSet_ball).inter measurableSet_ball
    let c : ℝ := D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)
    have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
    have hmono : (fun x : Pos => ENNReal.ofReal (‖h i x‖ * ‖h j x‖)) ≤
        S.indicator (fun _ : Pos => ENNReal.ofReal c) := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hb1 : ‖h i x‖ ≤ D * (ℓ ^ 2)⁻¹ := hterm_bound i x
        have hb2 : ‖h j x‖ ≤ D * (ℓ ^ 2)⁻¹ := hterm_bound j x
        have hnn1 := norm_nonneg (h i x)
        have hnn2 := norm_nonneg (h j x)
        have hbound : ‖h i x‖ * ‖h j x‖ ≤ c := by
          calc ‖h i x‖ * ‖h j x‖
              ≤ (D * (ℓ ^ 2)⁻¹) * (D * (ℓ ^ 2)⁻¹) :=
                mul_le_mul hb1 hb2 hnn2 (by positivity)
            _ = c := by dsimp [c]; ring
        exact ENNReal.ofReal_le_ofReal hbound
      · rw [Set.indicator_of_notMem hx]
        change ENNReal.ofReal (‖h i x‖ * ‖h j x‖) ≤ 0
        by_cases hi : x ∈ B i
        · have hj : x ∉ B j := fun hj => hx ⟨hi, hj⟩
          simp [hterm_zero j x hj]
        · simp [hterm_zero i x hi]
    calc (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖))
        ≤ ∫⁻ x : Pos, S.indicator (fun _ : Pos => ENNReal.ofReal c) x :=
          lintegral_mono hmono
      _ = ENNReal.ofReal c * (volume : Measure Pos) S := by
          rw [lintegral_indicator hSmeas]
          exact setLIntegral_const S (ENNReal.ofReal c)
  -- sum over the second index for each fixed first index
  have hinner_bound : ∀ i : Fin N,
      (∑ j : Fin N, (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖))) ≤
        ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
          ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3 * ((r i / 2) ^ 3 * (Real.pi * 4 / 3))) := by
    intro i
    let I : Finset (Fin N) := Finset.univ.filter fun j : Fin N =>
      ∃ x : Pos, x ∈ B i ∧ x ∈ B j
    have hcard := trkR1_overlap_card_le (M := M) hM hN X i
    have hcard' : (I.card : ℝ) ≤ 8 * M * (N : ℝ) * (r i) ^ 3 := by
      simpa [I, B, r, ℓ, Metric.mem_ball, dist_eq_norm] using hcard
    have hInter : ∀ j : Fin N, (volume : Measure Pos) (B i ∩ B j) ≤
        if j ∈ I then (volume : Measure Pos) (B i) else 0 := by
      intro j
      by_cases hj : j ∈ I
      · simp [hj]
        exact measure_mono Set.inter_subset_left
      · simp [hj]
        have hEmpty : B i ∩ B j = ∅ := by
          apply Set.not_nonempty_iff_eq_empty.mp
          intro hne
          exact hj (by
            simp [I]
            obtain ⟨x, hx⟩ := hne
            exact ⟨x, hx.1, hx.2⟩)
        rw [hEmpty, measure_empty]
    have hsum_vol : (∑ j : Fin N, (volume : Measure Pos) (B i ∩ B j)) ≤
        ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3) * (volume : Measure Pos) (B i) := by
      calc (∑ j : Fin N, (volume : Measure Pos) (B i ∩ B j))
          ≤ ∑ j : Fin N, (if j ∈ I then (volume : Measure Pos) (B i) else 0) :=
            Finset.sum_le_sum fun j _ => hInter j
        _ = ∑ j ∈ I, (volume : Measure Pos) (B i) := by
            rw [Finset.sum_ite]
            simp
        _ = (I.card : ℝ≥0∞) * (volume : Measure Pos) (B i) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3) * (volume : Measure Pos) (B i) := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            have hri : 0 < r i := hripos i
            have hcard_nonneg : 0 ≤ 8 * M * (N : ℝ) * (r i) ^ 3 := by positivity
            have hcast : ENNReal.ofReal (I.card : ℝ) ≤
                ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3) :=
              ENNReal.ofReal_le_ofReal hcard'
            have hIcast : (I.card : ℝ≥0∞) = ENNReal.ofReal (I.card : ℝ) := by
              norm_num
            rwa [hIcast]
    have hvol_ball : (volume : Measure Pos) (B i) =
        ENNReal.ofReal ((r i / 2) ^ 3 * (Real.pi * 4 / 3)) := by
      dsimp [B]
      have hri : 0 < r i := hripos i
      have hv := EuclideanSpace.volume_ball_fin_three (X i) (r i / 2)
      rw [hv, ← ENNReal.ofReal_pow (by positivity : 0 ≤ r i / 2) 3,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (r i / 2) ^ 3)]
    calc (∑ j : Fin N, (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖)))
        ≤ ∑ j : Fin N, ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
            (volume : Measure Pos) (B i ∩ B j) :=
          Finset.sum_le_sum fun j _ => hpair_bound i j
      _ = ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
            ∑ j : Fin N, (volume : Measure Pos) (B i ∩ B j) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
            (ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3) *
              (volume : Measure Pos) (B i)) := by
          exact mul_le_mul' le_rfl hsum_vol
      _ = ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
            ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3 *
              ((r i / 2) ^ 3 * (Real.pi * 4 / 3))) := by
          have hri : 0 < r i := hripos i
          rw [hvol_ball, ← ENNReal.ofReal_mul (by positivity :
            0 ≤ 8 * M * (N : ℝ) * (r i) ^ 3)]
  -- assemble the estimate
  have hlin_bound :
      (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2)) ≤
        ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N,
            (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖)) := by
    calc (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2))
        ≤ ∫⁻ x : Pos, ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (‖h i x‖ * ‖h j x‖) :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ∫⁻ x : Pos, ∑ i : Fin N, ∑ j : Fin N,
              ENNReal.ofReal (‖h i x‖ * ‖h j x‖) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ∑ i : Fin N, ∫⁻ x : Pos, ∑ j : Fin N,
              ENNReal.ofReal (‖h i x‖ * ‖h j x‖) := by
          congr 1
          refine lintegral_finsetSum Finset.univ fun i _ => ?_
          refine Finset.measurable_sum Finset.univ fun j _ => ?_
          exact Measurable.ennreal_ofReal ((hterm_meas i).norm.mul (hterm_meas j).norm)
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖)) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          refine lintegral_finsetSum Finset.univ fun j _ => ?_
          exact Measurable.ennreal_ofReal ((hterm_meas i).norm.mul (hterm_meas j).norm)
  have hsum_r_bound :
      (∑ i : Fin N, ∑ j : Fin N,
        (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖))) ≤
        ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
          ∑ i : Fin N, ENNReal.ofReal
            (8 * M * (N : ℝ) * (r i) ^ 3 * ((r i / 2) ^ 3 * (Real.pi * 4 / 3))) := by
    calc (∑ i : Fin N, ∑ j : Fin N,
          (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖)))
        ≤ ∑ i : Fin N, (ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
            ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3 *
              ((r i / 2) ^ 3 * (Real.pi * 4 / 3)))) :=
          Finset.sum_le_sum fun i _ => hinner_bound i
      _ = ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
            ∑ i : Fin N, ENNReal.ofReal
              (8 * M * (N : ℝ) * (r i) ^ 3 *
                ((r i / 2) ^ 3 * (Real.pi * 4 / 3))) := by
          rw [Finset.mul_sum]
  have hinner_real : (∑ i : Fin N,
      ENNReal.ofReal (8 * M * (N : ℝ) * (r i) ^ 3 *
        ((r i / 2) ^ 3 * (Real.pi * 4 / 3)))) =
      ENNReal.ofReal ((4 * Real.pi / 3) * M * (N : ℝ) * (∑ i : Fin N, (r i) ^ 6)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have hri : 0 < r i := hripos i
      positivity)]
    congr 1
    have hfactor :
        (∑ i : Fin N, (8 * M * (N : ℝ) * (r i) ^ 3 *
          ((r i / 2) ^ 3 * (Real.pi * 4 / 3)))) =
        (4 * Real.pi / 3) * M * (N : ℝ) * ∑ i : Fin N, (r i) ^ 6 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hfactor]
  have hsum_r6 : (∑ i : Fin N, (r i) ^ 6) =
      (N : ℝ) * trkR1U M ℓ N X * ℓ ^ 6 := by
    unfold trkR1U
    have hsum_div : (∑ j : Fin N, (r j / ℓ) ^ 6) =
        (∑ j : Fin N, (r j) ^ 6) * (ℓ ^ 6)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow]
      ring
    rw [hsum_div]
    field_simp [hNne, hellpos.ne']
  have hfinal_bound :
      (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2)) ≤
        ENNReal.ofReal (C * M * ℓ ^ 2 * trkR1U M ℓ N X) := by
    calc (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2))
        ≤ ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              (∫⁻ x : Pos, ENNReal.ofReal (‖h i x‖ * ‖h j x‖)) := hlin_bound
      _ ≤ ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            (ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
              ∑ i : Fin N, ENNReal.ofReal
                (8 * M * (N : ℝ) * (r i) ^ 3 *
                  ((r i / 2) ^ 3 * (Real.pi * 4 / 3)))) := by
          exact mul_le_mul' le_rfl hsum_r_bound
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            (ENNReal.ofReal (D ^ 2 * (((ℓ ^ 2)⁻¹) ^ 2)) *
              ENNReal.ofReal ((4 * Real.pi / 3) * M * (N : ℝ) *
                (∑ i : Fin N, (r i) ^ 6))) := by
          rw [hinner_real]
      _ = ENNReal.ofReal (C * M * ℓ ^ 2 * trkR1U M ℓ N X) := by
          rw [hsum_r6]
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [C]
          field_simp [hNne, hellpos.ne']
  simpa [ℓ, r] using hfinal_bound

end VPFPChaos.Tracking.R1

end
