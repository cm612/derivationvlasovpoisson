module

public import VPFPChaos.Tracking.A2.DualSmooth

/-!
# A2: tools for the duality layer

Hölder inner-product bounds, smooth pairing estimates, and real-`L^p` norm
identities used to transfer the interpolation bound to the conjugate exponent.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

lemma trkA2_integrable_norm_mul_of_Lp_Lq {F H : Pos → Pos} {p r : ℝ}
    (hpq : p.HolderConjugate r)
    (hFcont : Continuous F) (hHcont : Continuous H)
    (hFint : Integrable (fun x : Pos => ‖F x‖ ^ r) (volume : Measure Pos))
    (hHint : Integrable (fun x : Pos => ‖H x‖ ^ p) (volume : Measure Pos)) :
    Integrable (fun x : Pos => ‖F x‖ * ‖H x‖) (volume : Measure Pos) := by
  have hp0 : 0 < p := by linarith [Real.holderConjugate_iff.mp hpq]
  have hr0 : 0 < r := by linarith [Real.holderConjugate_iff.mp hpq.symm]
  have hMemF : MemLp F (ENNReal.ofReal r) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hFcont.aestronglyMeasurable hr0 hFint
  have hMemH : MemLp H (ENNReal.ofReal p) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hHcont.aestronglyMeasurable hp0 hHint
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) 1 := by
    simpa using Real.HolderConjugate.ennrealOfReal hpq
  have hraw : Integrable
      ((fun x : Pos => ‖H x‖) * (fun x : Pos => ‖F x‖)) (volume : Measure Pos) := by
    haveI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) 1 := hHT
    exact hMemH.norm.integrable_mul hMemF.norm
  refine hraw.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [mul_comm]

lemma trkA2_integrable_inner_of_Lp_Lq {F H : Pos → Pos} {p r : ℝ}
    (hpq : p.HolderConjugate r)
    (hFcont : Continuous F) (hHcont : Continuous H)
    (hFint : Integrable (fun x : Pos => ‖F x‖ ^ r) (volume : Measure Pos))
    (hHint : Integrable (fun x : Pos => ‖H x‖ ^ p) (volume : Measure Pos)) :
    Integrable (fun x : Pos => inner ℝ (F x) (H x)) (volume : Measure Pos) := by
  have hprod := trkA2_integrable_norm_mul_of_Lp_Lq hpq hFcont hHcont hFint hHint
  have hinner_cont : Continuous (fun x : Pos => inner ℝ (F x) (H x)) :=
    hFcont.inner hHcont
  refine hprod.mono' hinner_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h := abs_real_inner_le_norm (F x) (H x)
  simpa [Real.norm_eq_abs] using h

lemma trkA2_abs_integral_inner_le_Lp_Lq {F H : Pos → Pos} {p r : ℝ}
    (hpq : p.HolderConjugate r)
    (hFcont : Continuous F) (hHcont : Continuous H)
    (hFint : Integrable (fun x : Pos => ‖F x‖ ^ r) (volume : Measure Pos))
    (hHint : Integrable (fun x : Pos => ‖H x‖ ^ p) (volume : Measure Pos)) :
    |∫ x : Pos, inner ℝ (F x) (H x)| ≤
      (∫ x : Pos, ‖F x‖ ^ r) ^ (1 / r) * (∫ x : Pos, ‖H x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith [Real.holderConjugate_iff.mp hpq]
  have hr0 : 0 < r := by linarith [Real.holderConjugate_iff.mp hpq.symm]
  have hinner := trkA2_integrable_inner_of_Lp_Lq hpq hFcont hHcont hFint hHint
  have hprod := trkA2_integrable_norm_mul_of_Lp_Lq hpq hFcont hHcont hFint hHint
  have hMemF : MemLp F (ENNReal.ofReal r) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hFcont.aestronglyMeasurable hr0 hFint
  have hMemH : MemLp H (ENNReal.ofReal p) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hHcont.aestronglyMeasurable hp0 hHint
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq.symm hMemF hMemH
  have hholder' : (∫ x : Pos, ‖F x‖ * ‖H x‖) ≤
      (∫ x : Pos, ‖F x‖ ^ r) ^ (1 / r) * (∫ x : Pos, ‖H x‖ ^ p) ^ (1 / p) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hholder
  calc |∫ x : Pos, inner ℝ (F x) (H x)|
      ≤ ∫ x : Pos, |inner ℝ (F x) (H x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x : Pos, ‖F x‖ * ‖H x‖ := by
        refine integral_mono hinner.abs hprod fun x => ?_
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (F x) (H x)
    _ ≤ (∫ x : Pos, ‖F x‖ ^ r) ^ (1 / r) * (∫ x : Pos, ‖H x‖ ^ p) ^ (1 / p) := hholder'

lemma trkA2_memLp_TG_of_strong_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p : ℝ} (hp0 : 0 < p) {B : ℝ}
    (hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
      trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal B * trkA2_lp p G)
    {G : Pos → Pos} (hG : ContDiff ℝ 1 G) (hGs : HasCompactSupport G) :
    MemLp (trkA2_DKQ φ a G) (ENNReal.ofReal p) (volume : Measure Pos) := by
  have hGcont : Continuous G := hG.continuous
  have hG_int_p : Integrable (fun x : Pos => ‖G x‖ ^ p) (volume : Measure Pos) :=
    trkA2_integrable_norm_rpow_of_compact hGcont hGs hp0
  have hG_lp_eq := trkA2_lp_eq_ofReal_integral_rpow hp0 hGcont.aestronglyMeasurable hG_int_p
  have hG_lp_lt : trkA2_lp p G < ⊤ := by
    rw [hG_lp_eq]
    exact ENNReal.ofReal_lt_top
  have hTG_lp_lt : trkA2_lp p (trkA2_DKQ φ a G) < ⊤ :=
    (hstrong G hG hGs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_lp_lt)
  have hTG_cont : Continuous (trkA2_DKQ φ a G) := trkA2_DKQ_continuous hφ ha hG hGs
  have hTG_eLp_lt : eLpNorm (trkA2_DKQ φ a G) (ENNReal.ofReal p) (volume : Measure Pos) < ⊤ := by
    rw [← trkA2_lp_eq_eLpNorm_ofReal hp0 hTG_cont.aestronglyMeasurable]
    exact hTG_lp_lt
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hp0)).mpr hTG_eLp_lt

lemma trkA2_pairing_le_smooth {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p r : ℝ} (hpq : r.HolderConjugate p) {B : ℝ} (hB : 0 ≤ B)
    (hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
      trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal B * trkA2_lp p G)
    {Q G : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (hG : ContDiff ℝ 1 G) (hGs : HasCompactSupport G) :
    |∫ y : Pos, inner ℝ (trkA2_DKQ φ a Q y) (G y)| ≤
      B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
        (∫ z : Pos, ‖G z‖ ^ p) ^ (1 / p) := by
  have hp1 : 1 < p := (Real.holderConjugate_iff.mp hpq.symm).1
  have hr1 : 1 < r := (Real.holderConjugate_iff.mp hpq).1
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hQ_cont : Continuous Q := hQ.continuous
  have hQ_int_r : Integrable (fun x : Pos => ‖Q x‖ ^ r) (volume : Measure Pos) :=
    trkA2_integrable_norm_rpow_of_compact hQ_cont hQs hr0
  have hG_int_p : Integrable (fun x : Pos => ‖G x‖ ^ p) (volume : Measure Pos) :=
    trkA2_integrable_norm_rpow_of_compact hG.continuous hGs hp0
  have hTG_mem : MemLp (trkA2_DKQ φ a G) (ENNReal.ofReal p) (volume : Measure Pos) :=
    trkA2_memLp_TG_of_strong_bound hφ ha hp0 hstrong hG hGs
  have hTG_int_p : Integrable (fun x : Pos => ‖trkA2_DKQ φ a G x‖ ^ p)
      (volume : Measure Pos) := by
    have h := hTG_mem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hpair := trkA2_selfAdjoint_pairing hφ ha hQ hQs hG hGs
  have hTG_cont : Continuous (trkA2_DKQ φ a G) := trkA2_DKQ_continuous hφ ha hG hGs
  have hHolder := trkA2_abs_integral_inner_le_Lp_Lq hpq.symm hQ_cont hTG_cont hQ_int_r hTG_int_p
  -- Convert the strong `L^p` bound on `T G` to a real norm bound.
  have hTG_lp_eq := trkA2_lp_eq_ofReal_integral_rpow hp0 hTG_cont.aestronglyMeasurable hTG_int_p
  have hG_lp_eq := trkA2_lp_eq_ofReal_integral_rpow hp0 hG.continuous.aestronglyMeasurable hG_int_p
  have hstrong_real : (∫ x : Pos, ‖trkA2_DKQ φ a G x‖ ^ p) ^ (1 / p) ≤
      B * (∫ x : Pos, ‖G x‖ ^ p) ^ (1 / p) := by
    have h := hstrong G hG hGs
    rw [hTG_lp_eq, hG_lp_eq, ← ENNReal.ofReal_mul hB] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [hpair]
  calc |∫ y : Pos, inner ℝ (Q y) (trkA2_DKQ φ a G y)|
      ≤ (∫ y : Pos, ‖Q y‖ ^ r) ^ (1 / r) *
          (∫ y : Pos, ‖trkA2_DKQ φ a G y‖ ^ p) ^ (1 / p) := hHolder
    _ ≤ (∫ y : Pos, ‖Q y‖ ^ r) ^ (1 / r) *
          (B * (∫ y : Pos, ‖G y‖ ^ p) ^ (1 / p)) := by
        gcongr
    _ = B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
          (∫ z : Pos, ‖G z‖ ^ p) ^ (1 / p) := by ring

lemma trkA2_norm_rpow_sub_two_smul_self (r : ℝ) (hr : 2 ≤ r) (v : Pos) :
    ‖(‖v‖ ^ (r - 2)) • v‖ = ‖v‖ ^ (r - 1) := by
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    subst hv0
    simp [Real.zero_rpow (by linarith : r - 1 ≠ 0)]
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg v) (r - 2))]
    have h := Real.rpow_add hvpos (r - 2) 1
    rw [show r - 2 + 1 = r - 1 by ring, Real.rpow_one] at h
    exact h.symm

lemma trkA2_inner_rpow_sub_two_smul_self (r : ℝ) (hr : 2 ≤ r) (v : Pos) :
    inner ℝ v ((‖v‖ ^ (r - 2)) • v) = ‖v‖ ^ r := by
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    subst hv0
    simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    rw [inner_smul_right]
    have hsq : inner ℝ v v = ‖v‖ ^ (2 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, Real.rpow_two]
    rw [hsq]
    have h := Real.rpow_add hvpos (r - 2) 2
    rw [show r - 2 + 2 = r by ring] at h
    exact h.symm


lemma trkA2_realLp_eq_toReal_eLpNorm {H : Pos → Pos} (hH : Continuous H)
    {q : ℝ} (hq : 0 < q)
    (hHq : Integrable (fun x : Pos => ‖H x‖ ^ q) (volume : Measure Pos)) :
    (∫ x : Pos, ‖H x‖ ^ q) ^ (1 / q) =
      (eLpNorm H (ENNReal.ofReal q) (volume : Measure Pos)).toReal := by
  rw [← trkA2_lp_eq_eLpNorm_ofReal hq hH.aestronglyMeasurable,
    trkA2_lp_eq_ofReal_integral_rpow hq hH.aestronglyMeasurable hHq,
    ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) q) _

end VPFPChaos.Tracking.A2
