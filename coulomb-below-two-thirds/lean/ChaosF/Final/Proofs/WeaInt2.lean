module

public import ChaosF.Final.Proofs.WeaInt1

/-! # Job W3b, part 2: generic bounds and measurability for the centred pair terms (prefix `win_`)

For a density slice `F` bounded by `C e^{-c|x|} e^{-c|v|}` and a kernel `k` with `|k z w| <= 2K |z.1 - w.1|^-2`:
the one-variable projections `int k(z,w) F(w) dw` and the double projection are bounded uniformly in `z`, and the
joint measurability in `(u,z)` of the projections along a continuous curve follows from continuity of the integrands. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- `int |x - y|^-2 |F(y)| dy` is integrable and bounded uniformly in `x`. -/
theorem win_rho_int {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {F : Phase → ℝ} (hFm : Measurable F)
    (hFb : ∀ w : Phase, ‖F w‖ ≤ C * (Real.exp (-(c * ‖w.1‖)) * Real.exp (-(c * ‖w.2‖)))) (x : Pos) :
    Integrable (fun w : Phase => ‖x - w.1‖ ^ (-2 : ℝ) * ‖F w‖) ∧
      ∫ w : Phase, ‖x - w.1‖ ^ (-2 : ℝ) * ‖F w‖ ≤
        C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
  have hI : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun v => (Real.exp_pos _).le
  have hgm : Measurable (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖))) :=
    ((measurable_const.sub measurable_id).norm.pow_const (-2 : ℝ)).mul ((measurable_id.norm.const_mul c).neg.exp)
  have hgi : Integrable (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖))) := by
    refine (wc3_ind_int hc x).1.mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    exact wcb_kernel_major hc x y
  have hgI : ∫ y : Pos, ‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖)) ≤ 4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖)) := by
    rw [← (wc3_ind_int hc x).2]
    exact integral_mono hgi (wc3_ind_int hc x).1 fun y => wcb_kernel_major hc x y
  have hD : Integrable (fun w : Phase =>
      C * ((‖x - w.1‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖w.1‖))) * Real.exp (-(c * ‖w.2‖)))) :=
    ((MeasureTheory.Integrable.mul_prod hgi hI).const_mul C)
  have hpt : ∀ w : Phase, ‖‖x - w.1‖ ^ (-2 : ℝ) * ‖F w‖‖ ≤
      C * ((‖x - w.1‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖w.1‖))) * Real.exp (-(c * ‖w.2‖))) := by
    intro w
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    have h1 := mul_le_mul_of_nonneg_left (hFb w) (Real.rpow_nonneg (norm_nonneg (x - w.1)) (-2))
    calc ‖x - w.1‖ ^ (-2 : ℝ) * ‖F w‖
        ≤ ‖x - w.1‖ ^ (-2 : ℝ) * (C * (Real.exp (-(c * ‖w.1‖)) * Real.exp (-(c * ‖w.2‖)))) := h1
      _ = C * ((‖x - w.1‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖w.1‖))) * Real.exp (-(c * ‖w.2‖))) := by ring
  have hFi : Integrable (fun w : Phase => ‖x - w.1‖ ^ (-2 : ℝ) * ‖F w‖) := by
    refine hD.mono' (((measurable_const.sub measurable_fst).norm.pow_const (-2 : ℝ)).mul hFm.norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    exact hpt w
  refine ⟨hFi, ?_⟩
  calc ∫ w : Phase, ‖x - w.1‖ ^ (-2 : ℝ) * ‖F w‖
      ≤ ∫ w : Phase, C * ((‖x - w.1‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖w.1‖))) * Real.exp (-(c * ‖w.2‖))) :=
        integral_mono hFi hD fun w => by
          have := hpt w
          rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))] at this
    _ = C * ((∫ y : Pos, ‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        exact integral_prod_mul (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖)))
          (fun v : Pos => Real.exp (-(c * ‖v‖)))
    _ ≤ C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgI hI0) hC

/-- A centred projection `int k(z,w) F(w) dw` is bounded by `2K` times the uniform bound of `win_rho_int`. -/
theorem win_int_bd {c C K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) {F : Phase → ℝ} (hFm : Measurable F)
    (hFb : ∀ w : Phase, ‖F w‖ ≤ C * (Real.exp (-(c * ‖w.1‖)) * Real.exp (-(c * ‖w.2‖))))
    {k : Phase → Phase → ℝ} (hkb : ∀ z w, |k z w| ≤ (2 * K) * ‖z.1 - w.1‖ ^ (-2 : ℝ)) (z : Phase) :
    |∫ w : Phase, k z w * F w| ≤
      (2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖)))) := by
  obtain ⟨hi, hb⟩ := win_rho_int hc hC hFm hFb z.1
  have hint : Integrable (fun w : Phase => (2 * K) * (‖z.1 - w.1‖ ^ (-2 : ℝ) * ‖F w‖)) := hi.const_mul _
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · have hk := hkb z w
    rw [← Real.norm_eq_abs] at hk
    rw [norm_mul]
    calc ‖k z w‖ * ‖F w‖ ≤ ((2 * K) * ‖z.1 - w.1‖ ^ (-2 : ℝ)) * ‖F w‖ :=
          mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ = (2 * K) * (‖z.1 - w.1‖ ^ (-2 : ℝ) * ‖F w‖) := by ring
  · rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by linarith)

/-- The double projection `int (int k(w,w') F(w') dw') F(w) dw` is bounded (`F` a probability density). -/
theorem win_I0_bd {c C K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) {F : Phase → ℝ} (hFm : Measurable F)
    (hFb : ∀ w : Phase, ‖F w‖ ≤ C * (Real.exp (-(c * ‖w.1‖)) * Real.exp (-(c * ‖w.2‖))))
    (hF0 : ∀ w, 0 ≤ F w) (hFi : Integrable F) (hF1 : ∫ w, F w = 1)
    {k : Phase → Phase → ℝ} (hkb : ∀ z w, |k z w| ≤ (2 * K) * ‖z.1 - w.1‖ ^ (-2 : ℝ)) :
    |∫ w : Phase, ∫ w' : Phase, k w w' * F w * F w'| ≤
      (2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖)))) := by
  have hin : ∀ w : Phase, |∫ w' : Phase, k w w' * F w * F w'| ≤
      F w * ((2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) *
        ∫ v : Pos, Real.exp (-(c * ‖v‖))))) := by
    intro w
    have e : ∫ w' : Phase, k w w' * F w * F w' = F w * ∫ w' : Phase, k w w' * F w' := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      funext w'
      ring
    rw [e, abs_mul, abs_of_nonneg (hF0 w)]
    exact mul_le_mul_of_nonneg_left (win_int_bd hc hC hK hFm hFb hkb w) (hF0 w)
  calc |∫ w : Phase, ∫ w' : Phase, k w w' * F w * F w'|
      ≤ ∫ w : Phase, |∫ w' : Phase, k w w' * F w * F w'| := abs_integral_le_integral_abs
    _ ≤ ∫ w : Phase, F w * ((2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) *
        ∫ v : Pos, Real.exp (-(c * ‖v‖))))) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _)
          (hFi.mul_const _) (Filter.Eventually.of_forall hin)
    _ = (2 * K) * (C * ((4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) *
        ∫ v : Pos, Real.exp (-(c * ‖v‖)))) := by
        rw [MeasureTheory.integral_mul_const, hF1, one_mul]

/-- Measurability of a parametric integral over the phase variable, for a jointly continuous integrand. -/
theorem win_int_meas {G : (ℝ × Phase) × Phase → ℝ} (hG : Continuous G) :
    Measurable (fun q : ℝ × Phase => ∫ w : Phase, G (q, w)) :=
  (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Measurability of the outer parametric integral of a measurable integrand in `(u,w)`. -/
theorem win_int_meas2 {G : ℝ × Phase → ℝ} (hG : Measurable G) :
    Measurable (fun u : ℝ => ∫ w : Phase, G (u, w)) :=
  (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The pair integrand `k(u;z,w) F(u,w)` is jointly continuous in `(u,z,w)`. -/
theorem win_G1_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {Fq : ℝ × Phase → ℝ} (hFq : Continuous Fq)
    {Ak : ℝ × Phase → Pos} (hAk : Continuous Ak) :
    Continuous (fun p : (ℝ × Phase) × Phase =>
      inner ℝ (coreForce ζ ε (p.1.2.1 - p.2.1)) (Ak (p.1.1, p.1.2) - Ak (p.1.1, p.2)) * Fq (p.1.1, p.2)) := by
  have hcf : Continuous (coreForce ζ ε) := ChaosF.Proofs.cp_core_continuous hζ hε
  have e1 : Continuous fun p : (ℝ × Phase) × Phase => p.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have e2 : Continuous fun p : (ℝ × Phase) × Phase => p.2.1 := continuous_fst.comp continuous_snd
  have a1 : Continuous fun p : (ℝ × Phase) × Phase => Ak (p.1.1, p.1.2) :=
    hAk.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))
  have a2 : Continuous fun p : (ℝ × Phase) × Phase => Ak (p.1.1, p.2) :=
    hAk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have f1 : Continuous fun p : (ℝ × Phase) × Phase => Fq (p.1.1, p.2) :=
    hFq.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (((hcf.comp (e1.sub e2)).inner (a1.sub a2))).mul f1

end ChaosF
