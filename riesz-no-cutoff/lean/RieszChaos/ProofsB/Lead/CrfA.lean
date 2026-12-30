module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.TnsInt
public import RieszChaos.ProofsB.Lead.TnsKer
public import RieszChaos.ProofsB.SoftPositivity

@[expose] public section
open MeasureTheory Set Filter Topology
namespace RieszChaos.ProofsB

/-- Product majorant weight in one spatial or velocity variable. -/
noncomputable def crfPhi (x : Pos) : ℝ := ((1 + ‖x‖ ^ 2) ^ 2)⁻¹

lemma crfPhi_nonneg (x : Pos) : 0 ≤ crfPhi x := by
  unfold crfPhi; positivity

lemma crfPhi_le_one (x : Pos) : crfPhi x ≤ 1 := by
  unfold crfPhi
  apply inv_le_one_of_one_le₀
  have : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  nlinarith

lemma crfPhi_integrable : Integrable crfPhi := by
  refine tns_one_add_int.congr (Filter.Eventually.of_forall fun y => ?_)
  show (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) = crfPhi y
  rw [tns_rpow_m2 (by positivity)]
  rfl

lemma crf_pos {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) (z : Phase) : 0 < f r z :=
  SoftProfileCoulomb.positive_at hb hr z

lemma crf_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) : Measurable (f r) :=
  ((hb.regularity.slice_contDiff r hr).continuous).measurable

lemma crf_score_cont {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) : Continuous (velocityScore f r) := by
  obtain ⟨L, hL0, hL⟩ := hb.score_boundedLipschitz.lipschitz
  have hdist : ∀ z0 : Phase, Continuous (fun z : Phase => phaseDist z z0) := by
    intro z0
    unfold phaseDist phaseNorm phaseNormSq
    fun_prop
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hz : Tendsto (fun z : Phase => L * phaseDist z z0) (𝓝 z0) (𝓝 0) := by
    have h := ((hdist z0).tendsto z0).const_mul L
    simpa [phaseDist_self] using h
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => hL r hr z z0) hz

lemma crf_score_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B :=
  hb.score_boundedLipschitz.bounded

lemma crf_majorant {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ softTimeInterval T0, ∀ x v : Pos,
      f r (x, v) ≤ C * (crfPhi x * crfPhi v) := by
  obtain ⟨C0, hC0, hC⟩ := hb.regularity.rapid_decay 0 (by norm_num) 8
  refine ⟨C0, hC0, fun r hr x v => ?_⟩
  have h := hC r hr (x, v)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (crf_pos hb hr (x, v)).le] at h
  have hS : 0 ≤ 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) := by positivity
  have hjb : japaneseBracket ((x, v) : Phase) ^ 8 = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4 := by
    unfold japaneseBracket phaseNormSq
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hjb] at h
  have hD : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 ≤ (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4 := by
    have h1 : (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2) ≤ (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖)]
    have h2 : ((1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ 2 ≤ ((1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 = ((1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ 2 := by ring
      _ ≤ ((1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2) ^ 2 := h2
      _ = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4 := by ring
  have hDpos : 0 < (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 := by positivity
  have hprod : crfPhi x * crfPhi v = (((1 + ‖x‖ ^ 2) ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2))⁻¹ := by
    unfold crfPhi; rw [mul_inv]
  rw [hprod, ← div_eq_mul_inv, le_div_iff₀ hDpos]
  have h2 := mul_le_mul_of_nonneg_left hD (crf_pos hb hr (x, v)).le
  nlinarith

end RieszChaos.ProofsB
