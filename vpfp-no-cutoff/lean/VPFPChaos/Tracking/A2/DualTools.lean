module

public import VPFPChaos.Tracking.A2.Decay
public import VPFPChaos.Tracking.A2.DKQMeasurable

/-!
# A2: analytic tools for the duality layer

Conversions between `trkA2_lp` and the real `L^q` integral, decay-based
integrability for `DK_a * Q`, and the kernel Hölder estimate needed to pass
from smooth fields to all measurable `L^r` fields.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

lemma trkA2_lp_eq_eLpNorm_ofReal {q : ℝ} (hq : 0 < q) {F : Pos → Pos}
    (hF : AEStronglyMeasurable F (volume : Measure Pos)) :
    trkA2_lp q F = eLpNorm F (ENNReal.ofReal q) (volume : Measure Pos) := by
  unfold trkA2_lp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := ENNReal.ofReal q)
    (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hF]
  have hto : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [hto]
  congr 1
  refine lintegral_congr fun x => ?_
  have h1 : ‖F x‖ₑ ^ q = ENNReal.ofReal (‖F x‖ ^ q) := by
    rw [← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  exact h1.symm

lemma trkA2_lp_eq_ofReal_integral_rpow {q : ℝ} (hq : 0 < q) {F : Pos → Pos}
    (hF : AEStronglyMeasurable F (volume : Measure Pos))
    (hInt : Integrable (fun x : Pos => ‖F x‖ ^ q) (volume : Measure Pos)) :
    trkA2_lp q F =
      ENNReal.ofReal ((∫ x : Pos, ‖F x‖ ^ q) ^ (1 / q)) := by
  rw [trkA2_lp_eq_eLpNorm_ofReal hq hF]
  have hMem : MemLp F (ENNReal.ofReal q) (volume : Measure Pos) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hq)
      ENNReal.ofReal_ne_top hF]
    rw [ENNReal.toReal_ofReal hq.le]
    have hEq : (∫⁻ x : Pos, ‖F x‖ₑ ^ q) =
        ∫⁻ x : Pos, ENNReal.ofReal (‖F x‖ ^ q) := by
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) q)]
    exact ENNReal.ofReal_lt_top
  rw [hMem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hq.le, one_div]

lemma trkA2_memLp_of_integrable_rpow {E : Type*} [NormedAddCommGroup E]
    {F : Pos → E} (hF : AEStronglyMeasurable F (volume : Measure Pos))
    {q : ℝ} (hq : 0 < q)
    (hInt : Integrable (fun x : Pos => ‖F x‖ ^ q) (volume : Measure Pos)) :
    MemLp F (ENNReal.ofReal q) (volume : Measure Pos) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hF]
  rw [ENNReal.toReal_ofReal hq.le]
  have hEq : (∫⁻ x : Pos, ‖F x‖ₑ ^ q) =
      ∫⁻ x : Pos, ENNReal.ofReal (‖F x‖ ^ q) := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) q)]
  exact ENNReal.ofReal_lt_top

/-- Decay `|y|⁻²` gives integrability of every power `|F|^q` with `q > 3/2`. -/
lemma trkA2_integrable_norm_rpow_of_decay {F : Pos → Pos} (hF : Continuous F)
    {q C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) (hq : 3 / 2 < q)
    (hdec : ∀ y : Pos, R ≤ ‖y‖ → ‖F y‖ ≤ C * ‖y‖ ^ (-(2 : ℝ))) :
    Integrable (fun y : Pos => ‖F y‖ ^ q) (volume : Measure Pos) := by
  have hqpos : 0 < q := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos) R).exists_bound_of_continuousOn
    hF.norm.continuousOn
  set M0 : ℝ := max M 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  set K : ℝ := (R + 1) / R with hKdef
  have hKpos : 0 < K := by
    rw [hKdef]
    positivity
  set C1 : ℝ := M0 ^ q * (1 + R) ^ (2 * q) with hC1def
  set C2 : ℝ := C ^ q * K ^ (2 * q) with hC2def
  have hC1 : 0 ≤ C1 := by rw [hC1def]; positivity
  have hC2 : 0 ≤ C2 := by rw [hC2def]; positivity
  set Cb : ℝ := max C1 C2 with hCbdef
  have hCb : 0 ≤ Cb := by positivity
  have hdim : (Module.finrank ℝ Pos : ℝ) < 2 * q := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hdom : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(2 * q : ℝ)))
      (volume : Measure Pos) := by
    simpa using integrable_one_add_norm (μ := (volume : Measure Pos))
      (E := Pos) hdim
  have hmeas : AEStronglyMeasurable (fun y : Pos => ‖F y‖ ^ q) (volume : Measure Pos) :=
    (hF.measurable.norm.pow_const q).aestronglyMeasurable
  refine (hdom.const_mul Cb).mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  by_cases hy : ‖y‖ ≤ R
  · have hmem : y ∈ closedBall (0 : Pos) R := by
      simpa [mem_closedBall, dist_zero_right] using hy
    have hMy : ‖F y‖ ≤ M := by simpa using hM y hmem
    have hFy : ‖F y‖ ≤ M0 := hMy.trans (le_max_left M 0)
    have hpow : ‖F y‖ ^ q ≤ M0 ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hFy hqpos.le
    have hbase : (1 + R) ^ (-(2 * q : ℝ)) ≤ (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith : -(2 * q : ℝ) ≤ 0)
      linarith
    have hmul : M0 ^ q ≤ C1 * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
      have h1 : (1 + R) ^ (2 * q) * (1 + R) ^ (-(2 * q : ℝ)) = 1 := by
        rw [Real.rpow_neg (by positivity)]
        field_simp [show (1 + R) ≠ 0 by positivity]
      calc M0 ^ q = M0 ^ q * ((1 + R) ^ (2 * q) * (1 + R) ^ (-(2 * q : ℝ))) := by
            rw [h1, mul_one]
        _ ≤ M0 ^ q * ((1 + R) ^ (2 * q) * (1 + ‖y‖) ^ (-(2 * q : ℝ))) := by
            gcongr
        _ = C1 * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
            rw [hC1def]
            ring
    calc ‖F y‖ ^ q ≤ M0 ^ q := hpow
      _ ≤ C1 * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := hmul
      _ ≤ Cb * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
          gcongr
          exact le_max_left C1 C2
  · have hyR : R ≤ ‖y‖ := le_of_not_ge hy
    have hdec_y := hdec y hyR
    have hpow : ‖F y‖ ^ q ≤ (C * ‖y‖ ^ (-(2 : ℝ))) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hdec_y hqpos.le
    have hsplit : (C * ‖y‖ ^ (-(2 : ℝ))) ^ q =
        C ^ q * ‖y‖ ^ (-(2 * q : ℝ)) := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [show -(2 * q : ℝ) = (-(2 : ℝ)) * q by ring,
        Real.rpow_mul (norm_nonneg y)]
    have htri : 1 + ‖y‖ ≤ K * ‖y‖ := by
      calc 1 + ‖y‖ ≤ ‖y‖ / R + ‖y‖ := by
            gcongr
            exact (le_div_iff₀ hR).2 (by linarith)
        _ = K * ‖y‖ := by rw [hKdef]; field_simp [hR.ne']; ring
    have hbase : (1 + ‖y‖) ^ (-(2 * q : ℝ)) ≥
        K ^ (-(2 * q : ℝ)) * ‖y‖ ^ (-(2 * q : ℝ)) := by
      have hpow' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖y‖) htri
        (by linarith : -(2 * q : ℝ) ≤ 0)
      rw [Real.mul_rpow hKpos.le (norm_nonneg y)] at hpow'
      exact hpow'
    have hKinv : K ^ (-(2 * q : ℝ)) = ((K ^ 2) ^ q)⁻¹ := by
      rw [Real.rpow_neg hKpos.le, Real.rpow_mul hKpos.le]
      norm_num [Real.rpow_two]
    -- Compare `‖y‖^(-2q)` with `(1+‖y‖)^(-2q)`.
    have hbase' : K ^ (2 * q) * (K ^ (-(2 * q : ℝ)) * ‖y‖ ^ (-(2 * q : ℝ))) =
        ‖y‖ ^ (-(2 * q : ℝ)) := by
      have h1 : K ^ (2 * q) * K ^ (-(2 * q : ℝ)) = 1 := by
        rw [Real.rpow_neg hKpos.le]; field_simp [pow_ne_zero _ hKpos.ne']
      rw [← mul_assoc, h1, one_mul]
    have hbound : C ^ q * ‖y‖ ^ (-(2 * q : ℝ)) ≤
        C2 * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
      have hle : ‖y‖ ^ (-(2 * q : ℝ)) ≤
          K ^ (2 * q) * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ K ^ (2 * q))
        rw [hbase'] at this
        exact this
      calc C ^ q * ‖y‖ ^ (-(2 * q : ℝ))
          ≤ C ^ q * (K ^ (2 * q) * (1 + ‖y‖) ^ (-(2 * q : ℝ))) := by gcongr
        _ = C2 * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
            rw [hC2def]
            ring
    calc ‖F y‖ ^ q ≤ (C * ‖y‖ ^ (-(2 : ℝ))) ^ q := hpow
      _ = C ^ q * ‖y‖ ^ (-(2 * q : ℝ)) := hsplit
      _ ≤ C2 * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := hbound
      _ ≤ Cb * (1 + ‖y‖) ^ (-(2 * q : ℝ)) := by
          gcongr
          exact le_max_right C1 C2

lemma trkA2_DKQ_integrable_norm_rpow {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    {q : ℝ} (hq : 3 / 2 < q) :
    Integrable (fun y : Pos => ‖trkA2_DKQ φ a Q y‖ ^ q) (volume : Measure Pos) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := trkA2_DKQ_decay hφ ha hQ hQs
  exact trkA2_integrable_norm_rpow_of_decay (trkA2_DKQ_continuous hφ ha hQ hQs)
    hC hR hq hdec

/-- The kernel integrand is integrable against any measurable `L^r` field when the
mollified kernel belongs to `L^p`, `p` and `r` being Hölder conjugates; moreover the
resulting convolution satisfies the corresponding Hölder pointwise bound. -/
lemma trkA2_DKQ_Lr_representation {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p r : ℝ} (hpq : p.HolderConjugate r)
    {Q : Pos → Pos} (hQm : Measurable Q)
    (hQr : Integrable (fun z : Pos => ‖Q z‖ ^ r) (volume : Measure Pos)) (y : Pos) :
    Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Q z)) (volume : Measure Pos) ∧
      ‖trkA2_DKQ φ a Q y‖ ≤
        (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p) ^ (1 / p) *
          (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) := by
  have hpq' := Real.holderConjugate_iff.mp hpq
  have hp1 : 1 < p := hpq'.1
  have hr1 : 1 < r := (Real.holderConjugate_iff.mp hpq.symm).1
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hKcont : Continuous (fun z : Pos => trkA2_DKernelCLM φ a (y - z)) :=
    (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_const.sub continuous_id)
  have hKp : Integrable (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ p)
      (volume : Measure Pos) :=
    trkA2_DKernelCLM_integrable_pow hφ ha hp1
  have hKp_shift : Integrable (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p)
      (volume : Measure Pos) := hKp.comp_sub_left y
  have hMemK : MemLp (fun z : Pos => trkA2_DKernelCLM φ a (y - z))
      (ENNReal.ofReal p) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hKcont.aestronglyMeasurable hp0 hKp_shift
  have hMemQ : MemLp Q (ENNReal.ofReal r) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hQm.aestronglyMeasurable hr0 hQr
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) 1 := by
    simpa using Real.HolderConjugate.ennrealOfReal hpq
  have hprod_int : Integrable
      (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q z‖)
      (volume : Measure Pos) := by
    have hprod_raw : Integrable
        ((fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z)‖) *
          (fun z : Pos => ‖Q z‖)) (volume : Measure Pos) := by
      haveI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) 1 := hHT
      exact hMemK.norm.integrable_mul hMemQ.norm
    refine hprod_raw.congr (Filter.Eventually.of_forall fun z => ?_)
    rfl
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hMemK.norm hMemQ.norm
  have hholder' : (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q z‖) ≤
      (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p) ^ (1 / p) *
        (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hholder
  let zin : Pos → Pos := fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Q z)
  have hzin_meas : Measurable zin := by
    refine trkA2_measurable_pos (fun j => ?_)
    have hEq : (fun z : Pos => (zin z).ofLp j) = fun z : Pos =>
        ∑ i : Fin 3, Q z i *
          (trkA2_DKernelCLM φ a (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j := by
      funext z
      exact trkA2_clm_apply_coord (trkA2_DKernelCLM φ a (y - z)) (Q z) j
    rw [hEq]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hQi : Measurable (fun z : Pos => Q z i) :=
      ((trkA2_coord i).continuous.measurable).comp hQm
    have hKcomp : Measurable (fun z : Pos =>
        (trkA2_DKernelCLM φ a (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j) := by
      have hcont : Continuous (fun z : Pos =>
          (trkA2_DKernelCLM φ a (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j) :=
        ((trkA2_coord j).continuous).comp (hKcont.clm_apply continuous_const)
      exact hcont.measurable
    exact hQi.mul hKcomp
  have hzin_int : Integrable zin (volume : Measure Pos) :=
    hprod_int.mono' hzin_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z =>
        (trkA2_DKernelCLM φ a (y - z)).le_opNorm (Q z))
  refine ⟨hzin_int, ?_⟩
  rw [trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q) y]
  calc ‖∫ z : Pos, zin z‖
      ≤ ∫ z : Pos, ‖zin z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q z‖ := by
        refine integral_mono hzin_int.norm hprod_int fun z => ?_
        exact (trkA2_DKernelCLM φ a (y - z)).le_opNorm (Q z)
    _ ≤ (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p) ^ (1 / p) *
          (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) := hholder'

end VPFPChaos.Tracking.A2
