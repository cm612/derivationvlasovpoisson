module

public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.F3.KaBound
public import VPFPChaos.Tracking.F3.VolterraBounds

/-!
# Block F3: the `Q_{s,t}` `L^r` estimate

This file proves the deterministic estimate behind `VPFP-tracking.tex` L418--419:

* `trkF3_Q_norm_le`, `trkF3_Q_norm_rpow_le`: pointwise bounds for
  `‖Q_{s,t}(y)‖` via the weighted Hölder inequality, using `‖D_v X_{s,t}‖ ≤ K`;
* `trkF3_Q_Lr_le`: integrating over `y` with `∫ φ_a = 1` gives
  `∫ ‖Q_{s,t}(y)‖^r dy ≤ K^r B^{r-1} (ℓ_N^r(c(s)))^r`,
  i.e. `‖Q_{s,t}‖_{L^r} ≤ K B^{1-1/r} ‖c(s)‖_{ℓ_N^r}`.

The constants `B` and `K` bound the empirical fresh-cloud density and the response
derivative `trkF2_J`; neither is proved here (they come from the density estimate and
from S2 respectively).
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- A `trkF1_Mollifier` gives a nonnegative `φ_a` for `a > 0`. -/
lemma trkF3_phiA_nonneg {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (x : Pos) : 0 ≤ trkF1_phiA φ a x :=
  trkA1_phiA_nonneg (trkF3_F1_mollifier_A1 hφ) ha x

/-- `trkF3_ellNorm` raised to the `r`-th power recovers the averaged sum. -/
lemma trkF3_ellNorm_rpow_eq {N : ℕ} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u : Fin n → ℝ≥0∞) :
    (trkF3_ellNorm N r u) ^ r = (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n, u i ^ r := by
  unfold trkF3_ellNorm
  rw [one_div, ENNReal.rpow_inv_rpow hr.ne']

/-- Norm bound for `Q_{s,t}(y)` from the derivative bound `‖J_i‖ ≤ K`. -/
lemma trkF3_Q_norm_le
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (G : trkF2_FlowMap) (Z : ℝ → Config n)
    (s t : ℝ) (w' : Fin n → C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos) {K : ℝ}
    (_hK : 0 ≤ K) (hJ : ∀ i : Fin n, ‖trkF2_J G s t (Z s i) (w' i)‖ ≤ K) (y : Pos) :
    ‖trkF2_Q φ a N E G Z s t w' y‖ ≤
      (N : ℝ)⁻¹ * ∑ i : Fin n,
        trkF1_phiA φ a (y - ((G s t (Z s i) (w' i)) t).1) *
          (K * ‖trkF1_c φ a N E Z s i‖) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold trkF2_Q
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
  calc ‖∑ i : Fin n, (trkF1_phiA φ a (y - ((G s t (Z s i) (w' i)) t).1)) •
          ((trkF2_J G s t (Z s i) (w' i)) (trkF1_c φ a N E Z s i))‖
      ≤ ∑ i : Fin n, ‖(trkF1_phiA φ a (y - ((G s t (Z s i) (w' i)) t).1)) •
          ((trkF2_J G s t (Z s i) (w' i)) (trkF1_c φ a N E Z s i))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin n, trkF1_phiA φ a (y - ((G s t (Z s i) (w' i)) t).1) *
          (K * ‖trkF1_c φ a N E Z s i‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (trkF3_phiA_nonneg hφ ha _)]
        refine mul_le_mul_of_nonneg_left ?_ (trkF3_phiA_nonneg hφ ha _)
        calc ‖(trkF2_J G s t (Z s i) (w' i)) (trkF1_c φ a N E Z s i)‖
            ≤ ‖trkF2_J G s t (Z s i) (w' i)‖ * ‖trkF1_c φ a N E Z s i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * ‖trkF1_c φ a N E Z s i‖ :=
              mul_le_mul_of_nonneg_right (hJ i) (norm_nonneg _)

/-- Pointwise `r`-th power bound for `Q_{s,t}(y)` via weighted Hölder. -/
lemma trkF3_Q_norm_rpow_le
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (G : trkF2_FlowMap) (Z : ℝ → Config n)
    (s t : ℝ) (w' : Fin n → C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    {B K r : ℝ} (_hB : 0 ≤ B) (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hM : ∀ y : Pos, trkF3_cloudDensity φ a N
      (fun i : Fin n => ((G s t (Z s i) (w' i)) t).1) y ≤ B)
    (hJ : ∀ i : Fin n, ‖trkF2_J G s t (Z s i) (w' i)‖ ≤ K) (y : Pos) :
    ‖trkF2_Q φ a N E G Z s t w' y‖ ^ r ≤
      B ^ (r - 1) * ((N : ℝ)⁻¹ * ∑ i : Fin n,
        trkF1_phiA φ a (y - ((G s t (Z s i) (w' i)) t).1) *
          (K * ‖trkF1_c φ a N E Z s i‖) ^ r) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  let Y : Fin n → Pos := fun i => ((G s t (Z s i) (w' i)) t).1
  let w : Fin n → ℝ := fun i => (N : ℝ)⁻¹ * trkF1_phiA φ a (y - Y i)
  let d : Fin n → ℝ := fun i => K * ‖trkF1_c φ a N E Z s i‖
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := by
    intro i _
    exact mul_nonneg (inv_nonneg.mpr hNpos.le) (trkF3_phiA_nonneg hφ ha _)
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ d i := by
    intro i _
    exact mul_nonneg hK (norm_nonneg _)
  have hsumw : ∑ i : Fin n, w i = trkF3_cloudDensity φ a N Y y := by
    unfold trkF3_cloudDensity
    rw [Finset.mul_sum]
  have hWle : ∑ i : Fin n, w i ≤ B := by
    rw [hsumw]
    exact hM y
  have hW0 : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ => hw i (Finset.mem_univ i)
  have hV0 : 0 ≤ ∑ i : Fin n, w i * (d i) ^ r := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (hw i (Finset.mem_univ i)) (Real.rpow_nonneg (hd i (Finset.mem_univ i)) _)
  have hholder := trkF3_weighted_holder_real (Finset.univ : Finset (Fin n)) (r := r) hr hw hd
  have hstep1 : (∑ i : Fin n, w i * d i) ^ r ≤
      B ^ (r - 1) * ∑ i : Fin n, w i * (d i) ^ r := by
    have hS0 : 0 ≤ ∑ i : Fin n, w i * d i := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i (Finset.mem_univ i)) (hd i (Finset.mem_univ i))
    have hpow := Real.rpow_le_rpow hS0 hholder hr0
    have hrhs : ((∑ i : Fin n, w i) ^ (1 - 1 / r) *
        (∑ i : Fin n, w i * (d i) ^ r) ^ (1 / r)) ^ r =
        (∑ i : Fin n, w i) ^ (r - 1) * ∑ i : Fin n, w i * (d i) ^ r := by
      rw [Real.mul_rpow (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg hV0 _)]
      rw [← Real.rpow_mul hW0, ← Real.rpow_mul hV0]
      have hrne : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
      have hexp1 : (1 - 1 / r) * r = r - 1 := by field_simp
      have hexp2 : (1 / r) * r = 1 := by field_simp
      rw [hexp1, hexp2, Real.rpow_one]
    rw [hrhs] at hpow
    refine hpow.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hV0
    exact Real.rpow_le_rpow hW0 hWle (by linarith)
  have hQ := trkF3_Q_norm_le hφ ha hN G Z s t w' E hK hJ y
  have hQ0 : 0 ≤ ‖trkF2_Q φ a N E G Z s t w' y‖ := norm_nonneg _
  have hQr : ‖trkF2_Q φ a N E G Z s t w' y‖ ^ r ≤ (∑ i : Fin n, w i * d i) ^ r := by
    have hEq : (N : ℝ)⁻¹ * ∑ i : Fin n,
          trkF1_phiA φ a (y - Y i) * (K * ‖trkF1_c φ a N E Z s i‖) =
        ∑ i : Fin n, w i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold w d
      ring
    change ‖trkF2_Q φ a N E G Z s t w' y‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin n,
        trkF1_phiA φ a (y - Y i) * (K * ‖trkF1_c φ a N E Z s i‖) at hQ
    rw [hEq] at hQ
    exact Real.rpow_le_rpow hQ0 hQ hr0
  have hEq2 : ∑ i : Fin n, w i * (d i) ^ r =
      (N : ℝ)⁻¹ * ∑ i : Fin n,
        trkF1_phiA φ a (y - Y i) * (K * ‖trkF1_c φ a N E Z s i‖) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w d
    ring
  rw [hEq2] at hstep1
  exact hQr.trans hstep1

/-- **The `Q_{s,t}` `L^r` estimate**: integrating the pointwise bound over space gives
`∫ ‖Q_{s,t}(y)‖^r dy ≤ K^r B^{r-1} (ℓ_N^r(c(s)))^r`. -/
theorem trkF3_Q_Lr_le
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (G : trkF2_FlowMap) (Z : ℝ → Config n)
    (s t : ℝ) (w' : Fin n → C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) {r : ℝ} (hr : 1 ≤ r)
    (hM : ∀ y : Pos, trkF3_cloudDensity φ a N
      (fun i : Fin n => ((G s t (Z s i) (w' i)) t).1) y ≤ B)
    (hJ : ∀ i : Fin n, ‖trkF2_J G s t (Z s i) (w' i)‖ ≤ K) :
    ∫⁻ y : Pos, ENNReal.ofReal (‖trkF2_Q φ a N E G Z s t w' y‖) ^ r ∂volume ≤
      ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
        (trkF3_ellNorm N r (fun i : Fin n =>
          ENNReal.ofReal ‖trkF1_c φ a N E Z s i‖)) ^ r := by
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  let Y : Fin n → Pos := fun i => ((G s t (Z s i) (w' i)) t).1
  let u : Fin n → ℝ≥0∞ := fun i => ENNReal.ofReal ‖trkF1_c φ a N E Z s i‖
  have hBpow : 0 ≤ B ^ (r - 1) := Real.rpow_nonneg hB _
  have hKpow : 0 ≤ K ^ r := Real.rpow_nonneg hK _
  -- The `ofReal` of the summed real expression is the inner ENNReal sum.
  have hinner_eq : ∀ y : Pos,
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n,
          trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r) =
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
          ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r := by
    intro y
    have hterm : ∀ i : Fin n,
        ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r =
          ENNReal.ofReal (trkF1_phiA φ a (y - Y i) *
            ‖trkF1_c φ a N E Z s i‖ ^ r) := by
      intro i
      have hpow : (u i) ^ r = ENNReal.ofReal (‖trkF1_c φ a N E Z s i‖ ^ r) := by
        dsimp only [u]
        exact ENNReal.ofReal_rpow_of_nonneg (x := ‖trkF1_c φ a N E Z s i‖)
          (norm_nonneg _) hr0
      rw [hpow, ← ENNReal.ofReal_mul (trkF3_phiA_nonneg hφ ha _)]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n,
        trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (trkF3_phiA_nonneg hφ ha _) (Real.rpow_nonneg (norm_nonneg _) _)
    calc ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n,
          trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r)
        = ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (∑ i : Fin n,
            trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le)]
      _ = (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ i : Fin n,
            trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r) := by
          rw [ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
      _ = (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
            ENNReal.ofReal (trkF1_phiA φ a (y - Y i) *
              ‖trkF1_c φ a N E Z s i‖ ^ r) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
            mul_nonneg (trkF3_phiA_nonneg hφ ha _) (Real.rpow_nonneg (norm_nonneg _) _))]
      _ = (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
            ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  -- Pointwise bound after `ofReal`.
  have hpt : ∀ y : Pos,
      ENNReal.ofReal (‖trkF2_Q φ a N E G Z s t w' y‖) ^ r ≤
        ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
          ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
            ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r) := by
    intro y
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0]
    have hreal := trkF3_Q_norm_rpow_le hφ ha hN G Z s t w' E hB hK hr hM hJ y
    have hsum : ∑ i : Fin n,
        trkF1_phiA φ a (y - Y i) * (K * ‖trkF1_c φ a N E Z s i‖) ^ r =
        K ^ r * ∑ i : Fin n,
          trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.mul_rpow hK (norm_nonneg _)]
      ring
    rw [hsum] at hreal
    have hreal' : ‖trkF2_Q φ a N E G Z s t w' y‖ ^ r ≤
        K ^ r * B ^ (r - 1) * ((N : ℝ)⁻¹ * ∑ i : Fin n,
          trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r) := by
      calc ‖trkF2_Q φ a N E G Z s t w' y‖ ^ r
          ≤ B ^ (r - 1) * ((N : ℝ)⁻¹ * (K ^ r * ∑ i : Fin n,
              trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r)) := hreal
        _ = K ^ r * B ^ (r - 1) * ((N : ℝ)⁻¹ * ∑ i : Fin n,
              trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r) := by ring
    have hRHS : ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
          ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
            ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r) =
        ENNReal.ofReal (K ^ r * B ^ (r - 1) * ((N : ℝ)⁻¹ * ∑ i : Fin n,
          trkF1_phiA φ a (y - Y i) * ‖trkF1_c φ a N E Z s i‖ ^ r)) := by
      rw [← hinner_eq y, ← ENNReal.ofReal_mul (mul_nonneg hKpow hBpow)]
    rw [hRHS]
    exact ENNReal.ofReal_le_ofReal hreal'
  -- Measurability of the inner sum.
  have hmeas_term : ∀ i : Fin n,
      AEMeasurable (fun y : Pos => ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r)
        volume := by
    intro i
    have hcont : Continuous (fun y : Pos => trkF1_phiA φ a (y - Y i)) :=
      (trkA1_phiA_continuous hφ1 a).comp (continuous_id.sub continuous_const)
    exact (ENNReal.continuous_ofReal.comp hcont).aemeasurable.mul aemeasurable_const
  have hmeas_sum : AEMeasurable (fun y : Pos => ∑ i : Fin n,
      ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r) volume := by
    refine (Finset.measurable_sum (Finset.univ : Finset (Fin n)) ?_).aemeasurable
    intro i _
    have hcont : Continuous (fun y : Pos => trkF1_phiA φ a (y - Y i)) :=
      (trkA1_phiA_continuous hφ1 a).comp (continuous_id.sub continuous_const)
    exact (ENNReal.continuous_ofReal.comp hcont).measurable.mul measurable_const
  have hmeas_inner : AEMeasurable (fun y : Pos => (N : ℝ≥0∞)⁻¹ *
      ∑ i : Fin n, ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r) volume :=
    aemeasurable_const.mul hmeas_sum
  -- Evaluate each inner integral as `1 * u_i^r`.
  have hInt_term : ∀ i : Fin n,
      ∫⁻ y : Pos, ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r ∂volume =
        (u i) ^ r := by
    intro i
    have hneg_phi : ∀ z : Pos, trkF1_phiA φ a (-z) = trkF1_phiA φ a z :=
      fun z => trkA1_twoBall_phiA_neg hφ1 ha z
    have heven : (fun y : Pos => ENNReal.ofReal (trkF1_phiA φ a (y - Y i))) =
        fun y : Pos => ENNReal.ofReal (trkF1_phiA φ a (Y i - y)) := by
      funext y
      have harg : y - Y i = -(Y i - y) := by abel
      rw [harg, hneg_phi (Y i - y)]
    have hcontA : Continuous (fun y : Pos => trkF1_phiA φ a (y - Y i)) :=
      (trkA1_phiA_continuous hφ1 a).comp (continuous_id.sub continuous_const)
    have hrewrite : ∫⁻ y : Pos, ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r ∂volume =
        (∫⁻ y : Pos, ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) ∂volume) * (u i) ^ r :=
      lintegral_mul_const ((u i) ^ r)
        ((ENNReal.continuous_ofReal.comp hcontA).measurable)
    rw [hrewrite, heven, trkF3_lintegral_phiA_shift hφ ha (Y i), one_mul]
  have hInner : ∫⁻ y : Pos, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
        ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r ∂volume =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n, (u i) ^ r := by
    rw [lintegral_const_mul'' (N : ℝ≥0∞)⁻¹ hmeas_sum,
      trkF3_lintegral_finset_sum Finset.univ
        (fun i y => ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r)
        (fun i _ => hmeas_term i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => hInt_term i
  calc ∫⁻ y : Pos, ENNReal.ofReal (‖trkF2_Q φ a N E G Z s t w' y‖) ^ r ∂volume
      ≤ ∫⁻ y : Pos, ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
          ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
            ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r) ∂volume :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
          ∫⁻ y : Pos, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
            ENNReal.ofReal (trkF1_phiA φ a (y - Y i)) * (u i) ^ r ∂volume :=
        lintegral_const_mul'' _ hmeas_inner
    _ = ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
          ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin n, (u i) ^ r) := by rw [hInner]
    _ = ENNReal.ofReal (K ^ r * B ^ (r - 1)) *
          (trkF3_ellNorm N r u) ^ r := by
        rw [trkF3_ellNorm_rpow_eq (lt_of_lt_of_le zero_lt_one hr)]

end VPFPChaos.Tracking.F3
