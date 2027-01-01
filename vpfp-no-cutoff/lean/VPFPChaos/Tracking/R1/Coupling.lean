module

public import VPFPChaos.Tracking.R1.Density
public import VPFPChaos.Tracking.R1.FieldMap
public import VPFPChaos.Tracking.A3.TrkA3AllClosed
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import VPFPChaos.Tracking.R1.CouplingMiddle

/-!
# Block R1: comparison measures and the coupling estimate

This file defines the component measures of `trkR1_eta`, proves that
`trkR1_etaMeasure` is their normalized sum, identifies the A3 Coulomb field with
the adapted mollified field, and constructs an explicit product coupling whose
cost is bounded by the empirical distance and the `U` quantities.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- `couplingCost` is at most the cost of any explicit coupling. -/
lemma trkR1_couplingCost_le_measure {α : Type*} [MeasurableSpace α]
    (c : α → α → ℝ≥0∞) {μ μ' : Measure α} {π : Measure (α × α)}
    (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = μ') :
    couplingCost c μ μ' ≤ ∫⁻ q : α × α, c q.1 q.2 ∂π := by
  unfold couplingCost
  exact iInf_le_of_le π (iInf_le_of_le ⟨h1, h2⟩ le_rfl)

/-- Elementary scale bound: the `p`-moment of the stopping radii divided by `8` is
controlled by `ℓ/8 * U^{1/p}`. -/
lemma trkR1_radius_scale_rpow_le {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p)) ^ (1 / p) ≤
      (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N X) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hU_nonneg : 0 ≤ trkR1U M (trkR1Ell N) N X := by
    unfold trkR1U
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun i _ => ?_
    exact pow_nonneg (div_nonneg (le_of_lt (trkR1_radius_pos (M := M) hN X i))
      hellpos.le) 6
  have hsum_factor : (∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p)) =
      (trkR1Ell N / 8) ^ p * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri_eq : trkR1Radius M (trkR1Ell N) N X i / 8 =
        (trkR1Ell N / 8) * (trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) := by
      field_simp [hellpos.ne']
    rw [hri_eq, Real.mul_rpow (by positivity) (by
      exact div_nonneg (le_of_lt (trkR1_radius_pos (M := M) hN X i)) hellpos.le)]
  have hpow_le_six : (∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ p)) ≤
      ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ 6) := by
    refine Finset.sum_le_sum fun i _ => ?_
    let u := trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N
    have hu1 : 1 ≤ u := by
      dsimp [u]
      rw [one_le_div hellpos]
      exact trkR1_radius_ge_ell M N X i
    have hp6 : p ≤ (6 : ℝ) := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le hu1 hp6
    simpa [u, Real.rpow_natCast] using h
  have hU_eq : trkR1U M (trkR1Ell N) N X =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ 6) := by
    unfold trkR1U
    rfl
  have hmain_le : (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) ≤
      (trkR1Ell N / 8) ^ p * trkR1U M (trkR1Ell N) N X := by
    rw [hsum_factor]
    have hnonneg : 0 ≤ (trkR1Ell N / 8) ^ p := Real.rpow_nonneg (by positivity) p
    calc (N : ℝ)⁻¹ * ((trkR1Ell N / 8) ^ p * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ p))
        = (trkR1Ell N / 8) ^ p * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ p)) := by ring
      _ ≤ (trkR1Ell N / 8) ^ p * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ((trkR1Radius M (trkR1Ell N) N X i / trkR1Ell N) ^ 6)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le_six (inv_nonneg.mpr hNpos.le)) hnonneg
      _ = (trkR1Ell N / 8) ^ p * trkR1U M (trkR1Ell N) N X := by rw [← hU_eq]
  have hLHS_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) := by
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun i _ => ?_
    have hrx : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
      have := trkR1_radius_pos (M := M) hN X i
      positivity
    exact Real.rpow_nonneg hrx p
  have hroot := Real.rpow_le_rpow hLHS_nonneg hmain_le (by positivity : 0 ≤ 1 / p)
  have hrhs : ((trkR1Ell N / 8) ^ p * trkR1U M (trkR1Ell N) N X) ^ (1 / p) =
      (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N X) ^ (1 / p) := by
    have hℓ8 : 0 ≤ trkR1Ell N / 8 := by positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hℓ8 p) hU_nonneg]
    congr 1
    rw [← Real.rpow_mul hℓ8, mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact le_trans hroot (le_of_eq hrhs)

/-- The normalized coupling cost `(couplingCost)^{1/p}` between the two adapted
empirical measures is bounded by the empirical distance plus the `U` scale. -/
lemma trkR1_couplingCost_rpow_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X Y : Fin N → Pos)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (couplingCost (fun x y : Pos => ENNReal.ofReal (‖x - y‖ ^ p))
        (trkR1_etaMeasure φ M X) (trkR1_etaMeasure φ M Y)) ^ (1 / p) ≤
      (3 : ℝ≥0∞) *
        (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
          ENNReal.ofReal (trkR1Ell N *
            (1 + trkR1U M (trkR1Ell N) N X + trkR1U M (trkR1Ell N) N Y) ^ (1 / p))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNtc : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  let c : Pos → Pos → ℝ≥0∞ := fun x y => ENNReal.ofReal (‖x - y‖ ^ p)
  let C3 : ℝ := (3 : ℝ) ^ (p - 1)
  have hC3_nonneg : 0 ≤ C3 := by dsimp [C3]; positivity
  have hπ_int : (∫⁻ q : Pos × Pos, c q.1 q.2 ∂(trkR1_couplingMeasure φ M X Y)) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        ∫⁻ q : Pos × Pos, c q.1 q.2
          ∂((trkR1_componentMeasure φ M X i).prod
            (trkR1_componentMeasure φ M Y i)) := by
    unfold trkR1_couplingMeasure
    rw [lintegral_smul_measure, lintegral_finsetSum_measure]
    rfl
  let S : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p + ‖X i - Y i‖ ^ p +
      (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun i _ => ?_
    have hrx : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
      have := trkR1_radius_pos (M := M) hN X i
      positivity
    have hry : 0 ≤ trkR1Radius M (trkR1Ell N) N Y i / 8 := by
      have := trkR1_radius_pos (M := M) hN Y i
      positivity
    exact add_nonneg (add_nonneg (Real.rpow_nonneg hrx p) (Real.rpow_nonneg (norm_nonneg _) p))
      (Real.rpow_nonneg hry p)
  have hpi_bound : (∫⁻ q : Pos × Pos, c q.1 q.2 ∂(trkR1_couplingMeasure φ M X Y)) ≤
      ENNReal.ofReal (C3 * S) := by
    rw [hπ_int]
    have hsum_le : (∑ i : Fin N,
        ∫⁻ q : Pos × Pos, c q.1 q.2
          ∂((trkR1_componentMeasure φ M X i).prod
            (trkR1_componentMeasure φ M Y i))) ≤
        ∑ i : Fin N, ENNReal.ofReal (C3 *
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p + ‖X i - Y i‖ ^ p +
            (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [c, C3] using trkR1_component_prod_cost_le hφ hM hN X Y i hp1
    have hsum_ofReal : (∑ i : Fin N, ENNReal.ofReal (C3 *
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p + ‖X i - Y i‖ ^ p +
            (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p))) =
        ENNReal.ofReal (C3 * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p + ‖X i - Y i‖ ^ p +
            (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        rw [Finset.mul_sum]
      · intro i _
        exact mul_nonneg hC3_nonneg (by
          have hrx : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
            have := trkR1_radius_pos (M := M) hN X i
            positivity
          have hry : 0 ≤ trkR1Radius M (trkR1Ell N) N Y i / 8 := by
            have := trkR1_radius_pos (M := M) hN Y i
            positivity
          exact add_nonneg (add_nonneg (Real.rpow_nonneg hrx p)
            (Real.rpow_nonneg (norm_nonneg _) p)) (Real.rpow_nonneg hry p))
    calc (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N,
          ∫⁻ q : Pos × Pos, c q.1 q.2
            ∂((trkR1_componentMeasure φ M X i).prod
              (trkR1_componentMeasure φ M Y i)))
        ≤ (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N, ENNReal.ofReal (C3 *
            ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p + ‖X i - Y i‖ ^ p +
              (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p))) :=
          mul_le_mul' le_rfl hsum_le
      _ = (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (C3 * ∑ i : Fin N,
            ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p + ‖X i - Y i‖ ^ p +
              (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by rw [hsum_ofReal]
      _ = ENNReal.ofReal (C3 * S) := by
          have hNinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
            rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by norm_num,
              ENNReal.ofReal_inv_of_pos hNpos]
          rw [hNinv]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)⁻¹)]
          congr 1
          dsimp [S]
          ring
  have hcost_le : couplingCost c (trkR1_etaMeasure φ M X) (trkR1_etaMeasure φ M Y) ≤
      ∫⁻ q : Pos × Pos, c q.1 q.2 ∂(trkR1_couplingMeasure φ M X Y) :=
    trkR1_couplingCost_le_measure (μ := trkR1_etaMeasure φ M X)
      (μ' := trkR1_etaMeasure φ M Y) (π := trkR1_couplingMeasure φ M X Y) c
      (trkR1_couplingMeasure_fst (M := M) hφ hN X Y)
      (trkR1_couplingMeasure_snd (M := M) hφ hN X Y)
  have hcost_le_ofReal : couplingCost c (trkR1_etaMeasure φ M X) (trkR1_etaMeasure φ M Y) ≤
      ENNReal.ofReal (C3 * S) := le_trans hcost_le hpi_bound
  -- real scalar bound for `(C3 * S)^(1/p)`
  let D : ℝ := ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Y i‖ ^ p) ^ (1 / p)
  let W : ℝ := (1 + trkR1U M (trkR1Ell N) N X + trkR1U M (trkR1Ell N) N Y) ^ (1 / p)
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact Real.rpow_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) p)) _
  have hUx_nonneg : 0 ≤ trkR1U M (trkR1Ell N) N X := by
    unfold trkR1U
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun i _ => ?_
    exact pow_nonneg (div_nonneg (le_of_lt (trkR1_radius_pos (M := M) hN X i)) hellpos.le) 6
  have hUy_nonneg : 0 ≤ trkR1U M (trkR1Ell N) N Y := by
    unfold trkR1U
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun i _ => ?_
    exact pow_nonneg (div_nonneg (le_of_lt (trkR1_radius_pos (M := M) hN Y i)) hellpos.le) 6
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    exact Real.rpow_nonneg (by linarith) _
  have hS_split : S = (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) +
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Y i‖ ^ p +
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p) := by
    dsimp [S]
    simp_rw [Finset.sum_add_distrib]
    ring
  have hSroot_le : S ^ (1 / p) ≤ D + trkR1Ell N * W := by
    have hA_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) := by
      refine mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun i _ => ?_
      have hrx : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
        have := trkR1_radius_pos (M := M) hN X i
        positivity
      exact Real.rpow_nonneg hrx p
    have hB_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Y i‖ ^ p := by
      refine mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun i _ => ?_
      exact Real.rpow_nonneg (norm_nonneg _) p
    have hC_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p) := by
      refine mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun i _ => ?_
      have hry : 0 ≤ trkR1Radius M (trkR1Ell N) N Y i / 8 := by
        have := trkR1_radius_pos (M := M) hN Y i
        positivity
      exact Real.rpow_nonneg hry p
    have hinv_nonneg : 0 ≤ 1 / p := by positivity
    have hinv_le_one : 1 / p ≤ 1 := by
      rw [div_le_iff₀ hp0]
      linarith
    have h1 := Real.rpow_add_le_add_rpow hA_nonneg hB_nonneg hinv_nonneg hinv_le_one
    have h2 := Real.rpow_add_le_add_rpow (add_nonneg hA_nonneg hB_nonneg) hC_nonneg
      hinv_nonneg hinv_le_one
    have hcomb : ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Y i‖ ^ p) ^ (1 / p) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p)) ^ (1 / p) + D := by
      have hh := Real.rpow_add_le_add_rpow hA_nonneg hB_nonneg hinv_nonneg hinv_le_one
      dsimp [D]
      simpa using hh
    have hcomb2 : (((N : ℝ)⁻¹ * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Y i‖ ^ p) +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ^ (1 / p) ≤
        (((N : ℝ)⁻¹ * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p)) ^ (1 / p) + D) +
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ^ (1 / p) :=
      le_trans h2 (add_le_add_left hcomb _)
    have hXle := trkR1_radius_scale_rpow_le (M := M) hM hN X hp1 hp2
    have hYle := trkR1_radius_scale_rpow_le (M := M) hM hN Y hp1 hp2
    have hW_ge_x : (trkR1U M (trkR1Ell N) N X) ^ (1 / p) ≤ W := by
      dsimp [W]
      exact Real.rpow_le_rpow hUx_nonneg (by linarith) (by positivity)
    have hW_ge_y : (trkR1U M (trkR1Ell N) N Y) ^ (1 / p) ≤ W := by
      dsimp [W]
      exact Real.rpow_le_rpow hUy_nonneg (by linarith) (by positivity)
    have hWsum : (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N X) ^ (1 / p) +
        (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N Y) ^ (1 / p) ≤
        trkR1Ell N * W := by
      have h1 := mul_le_mul_of_nonneg_left hW_ge_x (by positivity : 0 ≤ trkR1Ell N / 8)
      have h2 := mul_le_mul_of_nonneg_left hW_ge_y (by positivity : 0 ≤ trkR1Ell N / 8)
      nlinarith [hellpos]
    calc S ^ (1 / p)
        ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p)) ^ (1 / p) + D +
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
              ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ^ (1 / p) := by
          -- rewrite hS_split in the same association
          have htarget : S ^ (1 / p) = ((((N : ℝ)⁻¹ * ∑ i : Fin N,
              ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p)) +
              (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i - Y i‖ ^ p) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ^ (1 / p) := by
            rw [hS_split]
          rw [htarget]
          exact hcomb2
      _ ≤ (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N X) ^ (1 / p) + D +
            (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N Y) ^ (1 / p) := by
          exact add_le_add (add_le_add hXle le_rfl) hYle
      _ = D + ((trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N X) ^ (1 / p) +
            (trkR1Ell N / 8) * (trkR1U M (trkR1Ell N) N Y) ^ (1 / p)) := by ring
      _ ≤ D + trkR1Ell N * W := add_le_add le_rfl hWsum
  have hroot_real : (C3 * S) ^ (1 / p) ≤ 3 * (D + trkR1Ell N * W) := by
    rw [Real.mul_rpow hC3_nonneg hS_nonneg]
    have hCroot_le : C3 ^ (1 / p) ≤ 3 := by
      dsimp [C3]
      have hexp : (p - 1) * (1 / p) ≤ 1 := by
        rw [mul_one_div, div_le_one hp0]
        linarith
      calc ((3 : ℝ) ^ (p - 1)) ^ (1 / p)
          = (3 : ℝ) ^ ((p - 1) * (1 / p)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 3 := Real.rpow_one 3
    exact mul_le_mul hCroot_le hSroot_le (Real.rpow_nonneg hS_nonneg _)
      (by norm_num)
  -- convert back to `ENNReal`
  have hrpow_le := ENNReal.rpow_le_rpow hcost_le_ofReal (by positivity : 0 ≤ 1 / p)
  have hofReal_rpow : (ENNReal.ofReal (C3 * S)) ^ (1 / p) =
      ENNReal.ofReal ((C3 * S) ^ (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC3_nonneg hS_nonneg) (by positivity)
  have hD_eq : ENNReal.ofReal D =
      avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) := by
    dsimp [D]
    exact (trkR1_avgNorm_ofReal hN hp0.le (fun i : Fin N => ‖X i - Y i‖)
      (fun i => norm_nonneg _)).symm
  have hstep1 : (couplingCost c (trkR1_etaMeasure φ M X) (trkR1_etaMeasure φ M Y)) ^ (1 / p) ≤
      (ENNReal.ofReal (C3 * S)) ^ (1 / p) := hrpow_le
  have hstep2 : (ENNReal.ofReal (C3 * S)) ^ (1 / p) =
      ENNReal.ofReal ((C3 * S) ^ (1 / p)) := hofReal_rpow
  have hstep3 : ENNReal.ofReal ((C3 * S) ^ (1 / p)) ≤
      ENNReal.ofReal (3 * (D + trkR1Ell N * W)) := ENNReal.ofReal_le_ofReal hroot_real
  have hstep4 : ENNReal.ofReal (3 * (D + trkR1Ell N * W)) =
      (3 : ℝ≥0∞) * (ENNReal.ofReal D + ENNReal.ofReal (trkR1Ell N * W)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [ENNReal.ofReal_add hD_nonneg (mul_nonneg hellpos.le hW_nonneg)]
    norm_num
  have hstep5 : (3 : ℝ≥0∞) * (ENNReal.ofReal D + ENNReal.ofReal (trkR1Ell N * W)) =
      (3 : ℝ≥0∞) *
        (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
          ENNReal.ofReal (trkR1Ell N *
            (1 + trkR1U M (trkR1Ell N) N X + trkR1U M (trkR1Ell N) N Y) ^ (1 / p))) := by
    rw [hD_eq]
  exact le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3
    (le_trans (le_of_eq hstep4) (le_of_eq hstep5))))

end VPFPChaos.Tracking.R1

end
