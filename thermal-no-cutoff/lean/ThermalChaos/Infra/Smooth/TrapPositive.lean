module

public import ThermalChaos.Setting.Geometry
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Kernel of the trap form: `‖w‖⁻² ‖v - w‖⁻²` as an extended nonnegative real. -/
noncomputable def gtK (v w : Pos) : ℝ≥0∞ := ENNReal.ofReal ((‖w‖ ^ 2)⁻¹ * (‖v - w‖ ^ 2)⁻¹)

/-- `J(v) = ∫ ‖w‖⁻² ‖v - w‖⁻² dw`. -/
noncomputable def gtJ (v : Pos) : ℝ≥0∞ := ∫⁻ w, gtK v w

theorem gtK_measurable (v : Pos) : Measurable (gtK v) := by
  unfold gtK
  fun_prop

theorem gt_rot (g : Pos ≃ₗᵢ[ℝ] Pos) (v : Pos) : gtJ (g v) = gtJ v := by
  have hmp := g.measurePreserving
  have key : ∀ z, gtK (g v) (g z) = gtK v z := by
    intro z
    unfold gtK
    simp [← map_sub]
  calc gtJ (g v) = ∫⁻ z, gtK (g v) (g z) := (hmp.lintegral_comp (gtK_measurable (g v))).symm
    _ = gtJ v := by simp only [key]; rfl

theorem gt_scale (r : ℝ) (hr : 0 < r) (v : Pos) :
    gtJ (r • v) = ENNReal.ofReal r⁻¹ * gtJ v := by
  have hn : Module.finrank ℝ Pos = 3 := by simp
  have hsc : ∀ φ : Pos → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ (r • w) = ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ z, φ z := by
    intro φ hφ
    have h1 := lintegral_map (μ := volume) (f := φ) (g := fun w : Pos => r • w) hφ
      (measurable_const_smul r)
    rw [Measure.map_addHaar_smul volume hr.ne', hn, lintegral_smul_measure, smul_eq_mul,
      abs_inv, abs_of_pos (pow_pos hr 3)] at h1
    exact h1.symm
  have hsm : Measurable (gtK (r • v)) := gtK_measurable _
  have key : ∀ w, gtK (r • v) (r • w) = ENNReal.ofReal ((r ^ 4)⁻¹) * gtK v w := by
    intro w
    unfold gtK
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    field_simp
  have hA : ∫⁻ w, gtK (r • v) (r • w) = ENNReal.ofReal ((r ^ 4)⁻¹) * gtJ v := by
    simp only [key]
    exact lintegral_const_mul _ (gtK_measurable v)
  have h : ENNReal.ofReal ((r ^ 3)⁻¹) * gtJ (r • v) = ENNReal.ofReal ((r ^ 4)⁻¹) * gtJ v := by
    rw [← hA]
    exact (hsc _ hsm).symm
  have hE : ENNReal.ofReal (r ^ 3) * ENNReal.ofReal ((r ^ 3)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have hF : ENNReal.ofReal (r ^ 3) * ENNReal.ofReal ((r ^ 4)⁻¹) = ENNReal.ofReal r⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc gtJ (r • v) = (ENNReal.ofReal (r ^ 3) * ENNReal.ofReal ((r ^ 3)⁻¹)) * gtJ (r • v) := by
        rw [hE, one_mul]
    _ = ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal ((r ^ 3)⁻¹) * gtJ (r • v)) := by ring
    _ = ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal ((r ^ 4)⁻¹) * gtJ v) := by rw [h]
    _ = ENNReal.ofReal r⁻¹ * gtJ v := by rw [← mul_assoc, hF, mul_comm]

theorem gt_unit (e : Pos) (he : ‖e‖ = 1) (v : Pos) (hv : v ≠ 0) :
    gtJ v = ENNReal.ofReal ‖v‖⁻¹ * gtJ e := by
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : ‖v‖ = ‖‖v‖ • e‖ := by
    rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
  have hg : Submodule.reflection (Submodule.span ℝ {v - ‖v‖ • e})ᗮ v = ‖v‖ • e :=
    Submodule.reflection_sub hnorm
  have h1 := gt_rot (Submodule.reflection (Submodule.span ℝ {v - ‖v‖ • e})ᗮ) v
  rw [hg, gt_scale ‖v‖ hr e] at h1
  exact h1.symm

/-- Local majorant of the trap kernel near the origin. -/
noncomputable def gtH (z : Pos) : ℝ≥0∞ :=
  (Metric.ball (0 : Pos) (1 / 2)).indicator (fun w => ENNReal.ofReal (4 * (‖w‖ ^ 2)⁻¹)) z

/-- Global majorant of the trap kernel at infinity. -/
noncomputable def gtG (z : Pos) : ℝ≥0∞ := ENNReal.ofReal (1296 * ((1 + ‖z‖) ^ 4)⁻¹)

theorem gtH_measurable : Measurable gtH := by
  unfold gtH
  exact Measurable.indicator (by fun_prop) measurableSet_ball

theorem gtG_measurable : Measurable gtG := by
  unfold gtG
  fun_prop

theorem gt_poly (a b : ℝ) (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (_h1 : 1 ≤ a + b)
    (h2 : a - 1 ≤ b) : (1 + a) ^ 4 ≤ 1296 * (a ^ 2 * b ^ 2) := by
  rcases le_total a 2 with h | h
  · have hb2 : 1 / 16 ≤ a ^ 2 * b ^ 2 := by
      have : 1 / 4 ≤ a ^ 2 := by nlinarith
      have : 1 / 4 ≤ b ^ 2 := by nlinarith
      nlinarith
    have : (1 + a) ^ 4 ≤ 81 := by
      have : 1 + a ≤ 3 := by linarith
      have h0 : 0 ≤ 1 + a := by linarith
      calc (1 + a) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ h0 this 4
        _ = 81 := by norm_num
    nlinarith
  · have hb' : a / 2 ≤ b := by linarith
    have hb2 : a ^ 2 / 4 ≤ b ^ 2 := by nlinarith
    have hA : (1 + a) ^ 4 ≤ 16 * a ^ 4 := by
      have : 1 + a ≤ 2 * a := by linarith
      have h0 : 0 ≤ 1 + a := by linarith
      calc (1 + a) ^ 4 ≤ (2 * a) ^ 4 := pow_le_pow_left₀ h0 this 4
        _ = 16 * a ^ 4 := by ring
    have hc : a ^ 4 ≤ a ^ 2 * b ^ 2 * 4 := by nlinarith [sq_nonneg a]
    nlinarith [sq_nonneg a, sq_nonneg b]

theorem gt_pointwise (e : Pos) (he : ‖e‖ = 1) (z : Pos) :
    gtK e z ≤ gtH z + gtH (e - z) + gtG z := by
  unfold gtK
  have htri : 1 ≤ ‖z‖ + ‖e - z‖ := by
    have := norm_add_le z (e - z)
    simp only [add_sub_cancel] at this
    linarith
  have hlow : ‖z‖ - 1 ≤ ‖e - z‖ := by
    have := norm_sub_norm_le z e
    rw [norm_sub_rev] at this
    linarith
  have hlow2 : 1 - ‖z‖ ≤ ‖e - z‖ := by
    have := norm_sub_norm_le e z
    linarith
  have hG0 : (0 : ℝ≥0∞) ≤ gtG z := zero_le
  have hH0 : (0 : ℝ≥0∞) ≤ gtH z := zero_le
  have hH1 : (0 : ℝ≥0∞) ≤ gtH (e - z) := zero_le
  by_cases ha : ‖z‖ < 1 / 2
  · have hz : gtH z = ENNReal.ofReal (4 * (‖z‖ ^ 2)⁻¹) := by
      unfold gtH
      rw [Set.indicator_of_mem (by simpa using ha)]
    have hbb : (1 / 2 : ℝ) ≤ ‖e - z‖ := by linarith
    have h4 : (‖e - z‖ ^ 2)⁻¹ ≤ 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hr : (‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹ ≤ 4 * (‖z‖ ^ 2)⁻¹ := by
      have : 0 ≤ (‖z‖ ^ 2)⁻¹ := by positivity
      nlinarith
    have hX : ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹) ≤ gtH z := by
      rw [hz]; exact ENNReal.ofReal_le_ofReal hr
    exact le_add_of_le_of_nonneg (le_trans hX (le_add_of_nonneg_right hH1)) hG0
  by_cases hb : ‖e - z‖ < 1 / 2
  · have hz : gtH (e - z) = ENNReal.ofReal (4 * (‖e - z‖ ^ 2)⁻¹) := by
      unfold gtH
      rw [Set.indicator_of_mem (by simpa using hb)]
    have haa : (1 / 2 : ℝ) ≤ ‖z‖ := by linarith
    have h4 : (‖z‖ ^ 2)⁻¹ ≤ 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hr : (‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹ ≤ 4 * (‖e - z‖ ^ 2)⁻¹ := by
      have : 0 ≤ (‖e - z‖ ^ 2)⁻¹ := by positivity
      nlinarith
    have hX : ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹) ≤ gtH (e - z) := by
      rw [hz]; exact ENNReal.ofReal_le_ofReal hr
    exact le_add_of_le_of_nonneg (le_trans (le_trans hX (le_add_of_nonneg_left hH0)) le_rfl) hG0
  · have ha' : (1 / 2 : ℝ) ≤ ‖z‖ := by linarith
    have hb' : (1 / 2 : ℝ) ≤ ‖e - z‖ := by linarith
    have hz1 : gtH z = 0 := by
      unfold gtH
      rw [Set.indicator_of_notMem (by simpa using ha)]
    have hz2 : gtH (e - z) = 0 := by
      unfold gtH
      rw [Set.indicator_of_notMem (by simpa using hb)]
    simp only [hz1, hz2, zero_add]
    have hP := gt_poly ‖z‖ ‖e - z‖ ha' hb' htri hlow
    have hpos2 : 0 < (1 + ‖z‖) ^ 4 := by positivity
    have h5 : (1 + ‖z‖) ^ 4 * ((‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹) ≤ 1296 := by
      have hpa : 0 < ‖z‖ ^ 2 * ‖e - z‖ ^ 2 := by positivity
      have : (‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹ = (‖z‖ ^ 2 * ‖e - z‖ ^ 2)⁻¹ := (mul_inv _ _).symm
      rw [this, ← div_eq_mul_inv, div_le_iff₀ hpa]
      linarith
    have hq : (‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹ ≤ 1296 * ((1 + ‖z‖) ^ 4)⁻¹ := by
      calc (‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹
          = ((1 + ‖z‖) ^ 4)⁻¹ * ((1 + ‖z‖) ^ 4 * ((‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹)) := by
            field_simp
        _ ≤ ((1 + ‖z‖) ^ 4)⁻¹ * 1296 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 1296 * ((1 + ‖z‖) ^ 4)⁻¹ := by ring
    unfold gtG
    exact ENNReal.ofReal_le_ofReal hq

theorem gtH_lt_top : ∫⁻ z, gtH z < ⊤ := by
  have hI1 : IntegrableOn (fun z : Pos => 4 * (‖z‖ ^ 2)⁻¹) (Metric.ball 0 (1 / 2)) := by
    have := (CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (r := 1 / 2) (by norm_num)
      (by norm_num)).const_mul 4
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  have h := hI1.lintegral_lt_top
  unfold gtH
  rw [lintegral_indicator measurableSet_ball]
  exact h

theorem gtG_lt_top : ∫⁻ z, gtG z < ⊤ := by
  have hr : (Module.finrank ℝ Pos : ℝ) < 4 := by norm_num [finrank_euclideanSpace]
  have hI := ((integrable_one_add_norm (μ := volume) (E := Pos) hr).const_mul 1296)
  have hI' : Integrable (fun z : Pos => 1296 * ((1 + ‖z‖) ^ 4)⁻¹) volume := by
    refine hI.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  exact hI'.lintegral_lt_top

theorem gt_fin (e : Pos) (he : ‖e‖ = 1) : gtJ e < ⊤ := by
  have hmono : gtJ e ≤ ∫⁻ z, (gtH z + gtH (e - z) + gtG z) :=
    lintegral_mono (gt_pointwise e he)
  have h2 : ∫⁻ z, gtH (e - z) = ∫⁻ z, gtH z :=
    (volume.measurePreserving_sub_left e).lintegral_comp gtH_measurable
  have hfin2 : ∫⁻ z, gtH (e - z) < ⊤ := by
    rw [h2]
    exact gtH_lt_top
  have hsplit : ∫⁻ z, (gtH z + gtH (e - z) + gtG z)
      = (∫⁻ z, gtH z) + (∫⁻ z, gtH (e - z)) + ∫⁻ z, gtG z :=
    (lintegral_add_right _ gtG_measurable).trans
      (congrArg (· + ∫⁻ z, gtG z)
        (lintegral_add_left (μ := volume) gtH_measurable (fun z => gtH (e - z))))
  have hsum : (∫⁻ z, gtH z) + (∫⁻ z, gtH (e - z)) + ∫⁻ z, gtG z < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨gtH_lt_top, hfin2⟩, gtG_lt_top⟩
  exact lt_of_le_of_lt (hmono.trans (le_of_eq hsplit)) hsum

theorem gt_pos (e : Pos) (_he : ‖e‖ = 1) : 0 < gtJ e := by
  unfold gtJ
  rw [MeasureTheory.lintegral_pos_iff_support (gtK_measurable e)]
  have hU : IsOpen ({0, e} : Set Pos)ᶜ := ((Set.toFinite ({0, e} : Set Pos)).isClosed).isOpen_compl
  have hne : ({0, e} : Set Pos)ᶜ.Nonempty := (Set.toFinite _).infinite_compl.nonempty
  have hsub : ({0, e} : Set Pos)ᶜ ⊆ Function.support (gtK e) := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    rw [Function.mem_support]
    unfold gtK
    have hz0 : z ≠ 0 := hz.1
    have hze : e - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz.2)
    have hp : 0 < (‖z‖ ^ 2)⁻¹ * (‖e - z‖ ^ 2)⁻¹ := by
      have : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have : 0 < ‖e - z‖ := norm_pos_iff.2 hze
      positivity
    exact (ENNReal.ofReal_pos.2 hp).ne'
  exact lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono hsub)

theorem gt_trans (x y : Pos) :
    ∫⁻ z, ENNReal.ofReal ((‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹) = gtJ (x - y) := by
  have hk : ∀ z, ENNReal.ofReal ((‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹) = gtK (x - y) (x - z) := by
    intro z
    unfold gtK
    congr 2
    have : x - y - (x - z) = -(y - z) := by abel
    rw [this, norm_neg]
  simp only [hk]
  unfold gtJ
  exact (volume.measurePreserving_sub_left x).lintegral_comp (gtK_measurable (x - y))

theorem gt_identity (e : Pos) (he : ‖e‖ = 1) (x y : Pos) (hxy : x ≠ y) :
    ∫⁻ z, ENNReal.ofReal ((‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹)
      = ENNReal.ofReal ‖x - y‖⁻¹ * gtJ e := by
  rw [gt_trans, gt_unit e he (x - y) (sub_ne_zero.2 hxy)]

theorem gtN_nonneg (v : Pos) : 0 ≤ (Metric.ball (0 : Pos) 1).indicator (fun w => ‖w‖⁻¹) v := by
  unfold Set.indicator
  split_ifs <;> positivity

theorem gtN_measurable : Measurable ((Metric.ball (0 : Pos) 1).indicator (fun w : Pos => ‖w‖⁻¹)) := by
  exact Measurable.indicator (by fun_prop) measurableSet_ball

theorem gtN_integrable :
    Integrable ((Metric.ball (0 : Pos) 1).indicator (fun w : Pos => ‖w‖⁻¹)) := by
  refine (integrable_indicator_iff measurableSet_ball).2 ?_
  have := CoulombCutoff.integrableOn_rpow_norm_ball (s := 1) (r := 1) (by norm_num) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [Real.rpow_neg_one]

theorem gtN_lt_top :
    ∫⁻ v, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator (fun w : Pos => ‖w‖⁻¹) v) < ⊤ :=
  gtN_integrable.lintegral_lt_top

theorem gt_real_pointwise (M : Pos → ℝ) (B : ℝ) (hB : ∀ x, |M x| ≤ B) (x y : Pos) :
    ‖x - y‖⁻¹ * (|M x| * |M y|)
      ≤ |M x| * (B * (Metric.ball (0 : Pos) 1).indicator (fun w : Pos => ‖w‖⁻¹) (x - y)
          + |M y|) := by
  have hMx := abs_nonneg (M x)
  have hMy := abs_nonneg (M y)
  have hBy := hB y
  have hinv := inv_nonneg.2 (norm_nonneg (x - y))
  by_cases h : ‖x - y‖ < 1
  · have hmem : x - y ∈ Metric.ball (0 : Pos) 1 := by
      rw [mem_ball_zero_iff]; exact h
    rw [Set.indicator_of_mem hmem]
    have h1 : ‖x - y‖⁻¹ * |M y| ≤ B * ‖x - y‖⁻¹ := by nlinarith
    have h2 : |M x| * (‖x - y‖⁻¹ * |M y|) ≤ |M x| * (B * ‖x - y‖⁻¹) :=
      mul_le_mul_of_nonneg_left h1 hMx
    nlinarith
  · have hmem : x - y ∉ Metric.ball (0 : Pos) 1 := by
      rw [mem_ball_zero_iff]; exact h
    rw [Set.indicator_of_notMem hmem]
    have hge : 1 ≤ ‖x - y‖ := le_of_not_gt h
    have hle : ‖x - y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    have h1 : ‖x - y‖⁻¹ * |M y| ≤ |M y| := by nlinarith
    have h2 : |M x| * (‖x - y‖⁻¹ * |M y|) ≤ |M x| * |M y| :=
      mul_le_mul_of_nonneg_left h1 hMx
    nlinarith

theorem gt_step4 (M : Pos → ℝ) (hM : Measurable M) (B : ℝ) (hB : ∀ x, |M x| ≤ B)
    (hi : Integrable M) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|)) < ⊤ := by
  set N : Pos → ℝ := (Metric.ball (0 : Pos) 1).indicator (fun w : Pos => ‖w‖⁻¹) with hNdef
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hAbsMeas : Measurable (fun x => |M x|) := continuous_abs.measurable.comp hM
  have hMabs : Integrable (fun x => |M x|) := hi.abs
  have hC1' : ∫⁻ x, ENNReal.ofReal |M x| < ⊤ := hMabs.lintegral_lt_top
  have hC1 : ∫⁻ y, ENNReal.ofReal |M y| < ⊤ := hMabs.lintegral_lt_top
  set C1 : ℝ≥0∞ := ENNReal.ofReal B * (∫⁻ v, ENNReal.ofReal (N v)) + ∫⁻ y, ENNReal.ofReal |M y|
    with hC1def
  have hC1fin : C1 < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top gtN_lt_top, hC1⟩
  have hpt : ∀ x y, ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|))
      ≤ ENNReal.ofReal |M x| * (ENNReal.ofReal B * ENNReal.ofReal (N (x - y))
          + ENNReal.ofReal |M y|) := by
    intro x y
    calc ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|))
        ≤ ENNReal.ofReal (|M x| * (B * N (x - y) + |M y|)) :=
          ENNReal.ofReal_le_ofReal (gt_real_pointwise M B hB x y)
      _ = ENNReal.ofReal |M x| * (ENNReal.ofReal B * ENNReal.ofReal (N (x - y))
          + ENNReal.ofReal |M y|) := by
          rw [ENNReal.ofReal_mul (abs_nonneg _),
            ENNReal.ofReal_add (mul_nonneg hB0 (gtN_nonneg _)) (abs_nonneg _),
            ENNReal.ofReal_mul hB0]
  have hNm : Measurable (fun v => ENNReal.ofReal (N v)) :=
    ENNReal.measurable_ofReal.comp gtN_measurable
  have hMm : Measurable (fun y => ENNReal.ofReal |M y|) :=
    ENNReal.measurable_ofReal.comp hAbsMeas
  have hinner : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal |M x| * (ENNReal.ofReal B * ENNReal.ofReal (N (x - y))
      + ENNReal.ofReal |M y|) = ENNReal.ofReal |M x| * C1 := by
    intro x
    have hsh : ∫⁻ y, ENNReal.ofReal (N (x - y)) = ∫⁻ v, ENNReal.ofReal (N v) :=
      (volume.measurePreserving_sub_left x).lintegral_comp hNm
    have hm1 : Measurable (fun y : Pos => ENNReal.ofReal B * ENNReal.ofReal (N (x - y))) :=
      measurable_const.mul (hNm.comp (measurable_const.sub measurable_id))
    calc ∫⁻ y, ENNReal.ofReal |M x| * (ENNReal.ofReal B * ENNReal.ofReal (N (x - y))
          + ENNReal.ofReal |M y|)
        = ENNReal.ofReal |M x| * ∫⁻ y, (ENNReal.ofReal B * ENNReal.ofReal (N (x - y))
          + ENNReal.ofReal |M y|) := lintegral_const_mul _ (hm1.add hMm)
      _ = ENNReal.ofReal |M x| * ((∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (N (x - y)))
          + ∫⁻ y, ENNReal.ofReal |M y|) := by
          rw [lintegral_add_left hm1]
      _ = ENNReal.ofReal |M x| * (ENNReal.ofReal B * (∫⁻ y, ENNReal.ofReal (N (x - y)))
          + ∫⁻ y, ENNReal.ofReal |M y|) := by
          have hfm : Measurable (fun y : Pos => ENNReal.ofReal (N (x - y))) :=
            hNm.comp (measurable_const.sub measurable_id)
          rw [lintegral_const_mul (ENNReal.ofReal B) hfm]
      _ = ENNReal.ofReal |M x| * C1 := by rw [hsh]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|))
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal |M x| * (ENNReal.ofReal B * ENNReal.ofReal (N (x - y))
          + ENNReal.ofReal |M y|) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x, ENNReal.ofReal |M x| * C1 := lintegral_congr fun x => hinner x
    _ = (∫⁻ x, ENNReal.ofReal |M x|) * C1 := lintegral_mul_const _ hMm
    _ < ⊤ := ENNReal.mul_lt_top hC1' hC1fin

theorem gt_diag : ∀ᵐ p ∂(volume : Measure (Pos × Pos)), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : Pos × Pos | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : (volume : Measure (Pos × Pos)) {p : Pos × Pos | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    simp [measure_singleton]
  exact ae_iff.2 (by simpa using h0)

theorem gt_kernel_real (e : Pos) (he : ‖e‖ = 1) (x y : Pos) (hxy : x ≠ y) :
    ∫ z, (‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹
      = ‖x - y‖⁻¹ * (gtJ e).toReal := by
  have hnn : 0 ≤ᵐ[volume] (fun z : Pos => (‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹) :=
    Filter.Eventually.of_forall fun z => by positivity
  have hmeas : AEStronglyMeasurable (fun z : Pos => (‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹) volume := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have h := gt_identity e he x y hxy
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The triple integrand `(x, y, z) ↦ ‖z-x‖⁻²‖z-y‖⁻² M x M y`, organised as `((x, y), z)`. -/
noncomputable def gtF (M : Pos → ℝ) (q : (Pos × Pos) × Pos) : ℝ :=
  ((‖q.1.1 - q.2‖ ^ 2)⁻¹ * M q.1.1) * ((‖q.1.2 - q.2‖ ^ 2)⁻¹ * M q.1.2)

theorem gtF_measurable (M : Pos → ℝ) (hM : Measurable M) : Measurable (gtF M) := by
  unfold gtF
  fun_prop

theorem gtF_norm (M : Pos → ℝ) (x y z : Pos) :
    ‖gtF M ((x, y), z)‖ = ((‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹) * (|M x| * |M y|) := by
  have h1 : |(‖x - z‖ ^ 2)⁻¹| = (‖x - z‖ ^ 2)⁻¹ := abs_of_nonneg (by positivity)
  have h2 : |(‖y - z‖ ^ 2)⁻¹| = (‖y - z‖ ^ 2)⁻¹ := abs_of_nonneg (by positivity)
  simp only [gtF, norm_mul, Real.norm_eq_abs, h1, h2]
  ring

theorem gt_fiber (e : Pos) (he : ‖e‖ = 1) (M : Pos → ℝ) (x y : Pos) (hxy : x ≠ y) :
    ∫⁻ z, ENNReal.ofReal ‖gtF M ((x, y), z)‖
      = gtJ e * ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|)) := by
  have hpt : ∀ z, ENNReal.ofReal ‖gtF M ((x, y), z)‖
      = ENNReal.ofReal ((‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹) * ENNReal.ofReal (|M x| * |M y|) := by
    intro z
    rw [gtF_norm, ENNReal.ofReal_mul (by positivity)]
  have hmeas : Measurable (fun z : Pos => ENNReal.ofReal ((‖x - z‖ ^ 2)⁻¹ * (‖y - z‖ ^ 2)⁻¹)) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  rw [lintegral_congr hpt, lintegral_mul_const _ hmeas, gt_identity e he x y hxy,
    ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)), ENNReal.ofReal_mul (abs_nonneg (M x))]
  ring

theorem gf_trap_form_nonneg {M : Pos → ℝ} (hM : Measurable M) (hb : ∃ B, ∀ x, |M x| ≤ B)
    (hi : Integrable M) :
    Integrable (fun p : Pos × Pos => ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)) ∧
      0 ≤ ∫ x, ∫ y, ‖x - y‖⁻¹ * (M x * M y) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨e, he⟩ : ∃ e : Pos, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hpos := gt_pos e he
  have hfin := gt_fin e he
  have hS := gt_step4 M hM B hB hi
  have hmeasP : Measurable (fun p : Pos × Pos => ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)) := by
    fun_prop
  have hmeasQ : Measurable (fun p : Pos × Pos => ENNReal.ofReal (‖p.1 - p.2‖⁻¹ * (|M p.1| * |M p.2|))) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hint : Integrable (fun p : Pos × Pos => ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)) := by
    refine ⟨hmeasP.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc ∫⁻ p : Pos × Pos, ENNReal.ofReal ‖‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)‖
        ≤ ∫⁻ p : Pos × Pos, ENNReal.ofReal (‖p.1 - p.2‖⁻¹ * (|M p.1| * |M p.2|)) := by
          refine lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul]
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|)) :=
          lintegral_prod _ hmeasQ.aemeasurable
      _ < ⊤ := hS
  refine ⟨hint, ?_⟩
  have hFint : Integrable (gtF M) (volume : Measure ((Pos × Pos) × Pos)) := by
    refine ⟨(gtF_measurable M hM).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc ∫⁻ q, ENNReal.ofReal ‖gtF M q‖
        = ∫⁻ p : Pos × Pos, ∫⁻ z, ENNReal.ofReal ‖gtF M (p, z)‖ :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp
            ((gtF_measurable M hM).norm)).aemeasurable
      _ = ∫⁻ p : Pos × Pos, gtJ e * ENNReal.ofReal (‖p.1 - p.2‖⁻¹ * (|M p.1| * |M p.2|)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [gt_diag] with p hp
          exact gt_fiber e he M p.1 p.2 hp
      _ = gtJ e * ∫⁻ p : Pos × Pos, ENNReal.ofReal (‖p.1 - p.2‖⁻¹ * (|M p.1| * |M p.2|)) :=
          lintegral_const_mul _ hmeasQ
      _ = gtJ e * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖⁻¹ * (|M x| * |M y|)) := by
          congr 1
          exact lintegral_prod _ hmeasQ.aemeasurable
      _ < ⊤ := ENNReal.mul_lt_top hfin hS
  set c : ℝ := (gtJ e).toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hΦ : ∀ p : Pos × Pos, p.1 ≠ p.2 →
      ∫ z, gtF M (p, z) = c * (‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)) := by
    intro p hp
    have hrw : ∀ z, gtF M (p, z)
        = (M p.1 * M p.2) * ((‖p.1 - z‖ ^ 2)⁻¹ * (‖p.2 - z‖ ^ 2)⁻¹) := by
      intro z
      unfold gtF
      ring
    simp only [hrw]
    rw [integral_const_mul, gt_kernel_real e he p.1 p.2 hp]
    ring
  have hswap : ∫ p : Pos × Pos, ∫ z, gtF M (p, z) = ∫ z, ∫ p : Pos × Pos, gtF M (p, z) :=
    integral_integral_swap hFint
  have hfac : ∀ z : Pos, ∫ p : Pos × Pos, gtF M (p, z)
      = (∫ x, (‖x - z‖ ^ 2)⁻¹ * M x) * (∫ y, (‖y - z‖ ^ 2)⁻¹ * M y) := by
    intro z
    exact integral_prod_mul (fun x => (‖x - z‖ ^ 2)⁻¹ * M x) (fun y => (‖y - z‖ ^ 2)⁻¹ * M y)
  have hLHS : ∫ p : Pos × Pos, ∫ z, gtF M (p, z)
      = c * ∫ p : Pos × Pos, ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gt_diag] with p hp
    exact hΦ p hp
  have hfinal : c * ∫ p : Pos × Pos, ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)
      = ∫ z, (∫ x, (‖x - z‖ ^ 2)⁻¹ * M x) * (∫ y, (‖y - z‖ ^ 2)⁻¹ * M y) := by
    rw [← hLHS, hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => hfac z)
  have hnn : 0 ≤ ∫ z, (∫ x, (‖x - z‖ ^ 2)⁻¹ * M x) * (∫ y, (‖y - z‖ ^ 2)⁻¹ * M y) :=
    integral_nonneg fun z => by
      have : (∫ x, (‖x - z‖ ^ 2)⁻¹ * M x) = (∫ y, (‖y - z‖ ^ 2)⁻¹ * M y) := rfl
      rw [this]
      exact mul_self_nonneg _
  have hI : 0 ≤ ∫ p : Pos × Pos, ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2) := by
    rw [← hfinal] at hnn
    exact (mul_nonneg_iff_of_pos_left hc).1 hnn
  have e2 : ∫ x, ∫ y, ‖x - y‖⁻¹ * (M x * M y)
      = ∫ p : Pos × Pos, ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2) :=
    (integral_prod (fun p : Pos × Pos => ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)) hint).symm
  rw [e2]
  exact hI
