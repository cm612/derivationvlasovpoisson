module

public import RieszChaos.ProofsB.WeightedSchur
public import RieszChaos.Proofs.PulledBackContinuity2

/-!
# Flat-profile operator estimates

Weight `f_t^{-1/4}` (extended by `1` on zeros), field boundedness, and the
weighted Schur bounds for the pulled-back linearised kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- The flat-profile weight `f_t^{-1/4}`, extended by `1` on `{f_t = 0}`. -/
noncomputable def flatWeight (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  if f t z = 0 then 1 else (f t z) ^ (-(1 / 4 : ℝ))

lemma flatWeight_pos (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase)
    (hnn : 0 ≤ f t z) : 0 < flatWeight f t z := by
  unfold flatWeight
  split_ifs with hz
  · norm_num
  · exact Real.rpow_pos_of_pos (lt_of_le_of_ne hnn (Ne.symm hz)) _

lemma flatWeight_measurable {f : ℝ → Phase → ℝ} (t : ℝ)
    (hcont : Continuous (fun z : Phase => f t z)) :
    Measurable (flatWeight f t) := by
  have hset : MeasurableSet {z : Phase | f t z = 0} :=
    hcont.measurable (measurableSet_singleton (0 : ℝ))
  have hbranch : Measurable (fun z : Phase => (f t z) ^ (-(1 / 4 : ℝ))) :=
    hcont.measurable.pow_const _
  exact Measurable.ite hset measurable_const hbranch

lemma flatWeight_mul {f : ℝ → Phase → ℝ} {t : ℝ} (z : Phase)
    (hnn : 0 ≤ f t z) :
    flatWeight f t z * f t z = (f t z) ^ (3 / 4 : ℝ) := by
  unfold flatWeight
  by_cases hz : f t z = 0
  · rw [if_pos hz, hz, one_mul]
    exact (Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)).symm
  · have hpos : 0 < f t z := lt_of_le_of_ne hnn (Ne.symm hz)
    rw [if_neg hz]
    calc (f t z) ^ (-(1 / 4 : ℝ)) * f t z
        = (f t z) ^ (-(1 / 4 : ℝ)) * (f t z) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (f t z) ^ (-(1 / 4 : ℝ) + 1) := by rw [← Real.rpow_add hpos]
      _ = (f t z) ^ (3 / 4 : ℝ) := by congr 1; norm_num

/-- A uniform positive lower bound for the flat weight. -/
theorem flatWeight_lower_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      c ≤ flatWeight f t z := by
  obtain ⟨C0, hC0, hC0b⟩ := h.schwartz.bound 0 16
  have hle : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ max C0 1 := by
    intro t ht z
    have hb := hC0b t ht z
    rw [norm_iteratedFDeriv_zero] at hb
    have hjb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
    have hpow : 1 ≤ japaneseBracket z ^ (16 : ℕ) := one_le_pow₀ hjb1
    have hnorm : ‖f t z‖ ≤ C0 := by
      calc ‖f t z‖ = 1 * ‖f t z‖ := (one_mul _).symm
        _ ≤ japaneseBracket z ^ (16 : ℕ) * ‖f t z‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ ≤ C0 := by simpa using hb
    have hnn := h.nonnegative t ht z
    have : f t z = ‖f t z‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact this.trans_le (hnorm.trans (le_max_left _ _))
  refine ⟨(max C0 1) ^ (-(1 / 4 : ℝ)), Real.rpow_pos_of_pos (by positivity) _,
    fun t ht z => ?_⟩
  have hM1 : 1 ≤ max C0 1 := le_max_right _ _
  have hposM : 0 < max C0 1 := by linarith
  unfold flatWeight
  by_cases hz : f t z = 0
  · rw [if_pos hz]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  · rw [if_neg hz]
    have hpos : 0 < f t z := lt_of_le_of_ne (h.nonnegative t ht z) (Ne.symm hz)
    exact Real.rpow_le_rpow_of_nonpos hpos (hle t ht z) (by norm_num)

/-- Decay in the explicit `japaneseBracket^{-16}` form. -/
lemma flat_decay16 {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(16 : ℝ)) := by
  obtain ⟨C0, hC0, hC0b⟩ := h.schwartz.bound 0 16
  refine ⟨C0, hC0, fun t ht z => ?_⟩
  have hb := hC0b t ht z
  rw [norm_iteratedFDeriv_zero] at hb
  have hb' : japaneseBracket z ^ (16 : ℕ) * ‖f t z‖ ≤ C0 := by simpa using hb
  have hpos : 0 < japaneseBracket z := by
    unfold japaneseBracket
    exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg z])
  have h16 : japaneseBracket z ^ (16 : ℝ) = japaneseBracket z ^ (16 : ℕ) :=
    Real.rpow_natCast (japaneseBracket z) 16
  rw [← h16] at hb'
  have hpow : japaneseBracket z ^ (-(16 : ℝ)) =
      (japaneseBracket z ^ (16 : ℝ))⁻¹ := by rw [Real.rpow_neg hpos.le]
  rw [hpow]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos 16)).2 (by simpa [mul_comm] using hb')

/-- Uniform Riesz-kernel convolution bound against `f_t^{1/2}`. -/
theorem flat_conv_half_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
        ENNReal.ofReal C := by
  obtain ⟨C0, hC0, hdecay⟩ := flat_decay16 h
  have hsqrt_nonneg : 0 ≤ Real.sqrt C0 := Real.sqrt_nonneg _
  have hfhalf : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      (f t w) ^ (1 / 2 : ℝ) ≤ Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by
    intro t ht w
    have hnn := h.nonnegative t ht w
    have hb := hdecay t ht w
    have hnorm : ‖f t w‖ = f t w := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm] at hb
    have hpos : 0 < japaneseBracket w := by
      unfold japaneseBracket
      exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg w])
    calc (f t w) ^ (1 / 2 : ℝ)
        ≤ (C0 * japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hnn hb (by norm_num)
      _ = (Real.sqrt C0) * (japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hC0 (Real.rpow_nonneg hpos.le _),
            show C0 ^ (1 / 2 : ℝ) = Real.sqrt C0 by
              rw [Real.sqrt_eq_rpow]]
      _ = Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by
          congr 1
          rw [← Real.rpow_mul hpos.le]
          congr 1
          norm_num
  -- integral of the Japanese-bracket majorant against the Riesz kernel
  let A : Pos → ENNReal := fun y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))
  have hAint : Integrable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hAfin : ∫⁻ y : Pos, A y ∂(volume : Measure Pos) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAint
      (Filter.Eventually.of_forall fun y => by positivity)]
    exact ENNReal.ofReal_lt_top
  have hI_A : Integrable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) := hAint
  set IA : ℝ := ∫ y : Pos, (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))
  have hIA0 : 0 ≤ IA := integral_nonneg fun y => by positivity
  have hqI := pr_q_integrable hα
  set Q : ℝ := ∫ y : Pos, pr_q α y
  have hQ0 : 0 ≤ Q := integral_nonneg fun y => pr_q_nonneg α y
  refine ⟨Real.sqrt C0 * ((Q + IA) * IA), mul_nonneg hsqrt_nonneg (mul_nonneg (add_nonneg hQ0 hIA0) hIA0),
    fun t ht x => ?_⟩
  -- pointwise comparison to the q+1 majorant
  have hKle : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ≤
      ENNReal.ofReal (pr_q α (x - w.1)) + 1 := by
    intro w
    calc ENNReal.ofReal ‖rieszKernel α (x - w.1)‖
        ≤ ENNReal.ofReal (pr_q α (x - w.1) + 1) :=
          ENNReal.ofReal_le_ofReal (pr_norm_le_q_add_one hα (x - w.1))
      _ = ENNReal.ofReal (pr_q α (x - w.1)) + 1 := by
          rw [ENNReal.ofReal_add (pr_q_nonneg α _) zero_le_one, ENNReal.ofReal_one]
  have hstep : ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
      ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal (Real.sqrt C0) *
        ∫⁻ w : Phase, (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
          ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (Real.sqrt C0))
      (fun w : Phase => (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    calc ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
        ≤ (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
          ENNReal.ofReal (Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ))) :=
            mul_le_mul (hKle w) (ENNReal.ofReal_le_ofReal (hfhalf t ht w)) bot_le bot_le
      _ = ENNReal.ofReal (Real.sqrt C0) *
          ((ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
            ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) := by
            rw [ENNReal.ofReal_mul hsqrt_nonneg]
            ring
  have hproddecay : ∀ w : Phase,
      ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ≤
        ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ))) *
          ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ))) := by
    intro w
    rcases w with ⟨y, v⟩
    have hle := one_add_phaseNormSq_rpow_neg_four_le y v
    have hnn0 : 0 ≤ 1 + phaseNormSq ((y, v) : Phase) := by
      linarith [phaseNormSq_nonneg ((y, v) : Phase)]
    have hjb : japaneseBracket ((y, v) : Phase) ^ (-(8 : ℝ)) =
        (1 + phaseNormSq ((y, v) : Phase)) ^ (-(4 : ℝ)) := by
      unfold japaneseBracket
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn0]
      congr 1
      norm_num
    have hnn1 : 0 ≤ (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hnn2 : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [hjb, ← ENNReal.ofReal_mul hnn1]
    exact ENNReal.ofReal_le_ofReal hle
  have hsecond : ∫⁻ w : Phase, (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
      ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal ((Q + IA) * IA) := by
    have hmono : ∀ w : Phase, (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ≤
        (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
          (ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ))) *
            ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ)))) := by
      intro w
      exact mul_le_mul_of_nonneg_left (hproddecay w) bot_le
    calc ∫⁻ w : Phase, (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
          ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
            (ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ))) *
              ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ)))) ∂(volume : Measure Phase) :=
          lintegral_mono hmono
      _ = (∫⁻ y : Pos, (ENNReal.ofReal (pr_q α (x - y)) + 1) *
              ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ∂(volume : Measure Pos)) *
            ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
              ∂(volume : Measure Pos) := by
          have hcontA : Continuous (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) :=
            (continuous_const.add (continuous_norm.pow 2)).rpow_const
              (fun y => Or.inl (by
                change (1 : ℝ) + ‖y‖ ^ 2 ≠ 0
                have h2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
                nlinarith))
          have hmeasA : Measurable (fun y : Pos => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))) :=
            ENNReal.measurable_ofReal.comp hcontA.measurable
          have hmeasQ : Measurable (fun y : Pos => ENNReal.ofReal (pr_q α (x - y))) :=
            ENNReal.measurable_ofReal.comp
              ((pr_q_measurable α).comp (measurable_const.sub measurable_id))
          have hf_meas : AEMeasurable (fun y : Pos =>
              (ENNReal.ofReal (pr_q α (x - y)) + 1) *
                ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))) (volume : Measure Pos) :=
            (hmeasQ.add measurable_const).aemeasurable.mul hmeasA.aemeasurable
          have hg_meas : AEMeasurable (fun v : Pos =>
              ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))) (volume : Measure Pos) :=
            hmeasA.aemeasurable
          rw [Measure.volume_eq_prod]
          simpa only [mul_assoc] using
            lintegral_prod_mul (μ := (volume : Measure Pos))
              (ν := (volume : Measure Pos)) hf_meas hg_meas
      _ ≤ (ENNReal.ofReal Q + ENNReal.ofReal IA) *
            ENNReal.ofReal IA := by
          have hAy : ∀ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ≤ 1 := by
            intro y
            have hbase : 1 ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
            have hle := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : (-(2 : ℝ)) ≤ 0)
            rw [show (1 : ENNReal) = ENNReal.ofReal 1 by rw [ENNReal.ofReal_one]]
            exact ENNReal.ofReal_le_ofReal hle
          have hfirst : ∫⁻ y : Pos, (ENNReal.ofReal (pr_q α (x - y)) + 1) *
              ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ∂(volume : Measure Pos) ≤
              ENNReal.ofReal Q + ENNReal.ofReal IA := by
            have hAmeas : Measurable (fun y : Pos => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))) := by
              have hcont : Continuous (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) :=
                (continuous_const.add (continuous_norm.pow 2)).rpow_const
                  (fun y => Or.inl (by
                change (1 : ℝ) + ‖y‖ ^ 2 ≠ 0
                have h2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
                nlinarith))
              exact ENNReal.measurable_ofReal.comp hcont.measurable
            have hqmeas : Measurable (fun y : Pos => ENNReal.ofReal (pr_q α (x - y))) :=
              ENNReal.measurable_ofReal.comp
                ((pr_q_measurable α).comp (measurable_const.sub measurable_id))
            have hpt : ∀ y : Pos, (ENNReal.ofReal (pr_q α (x - y)) + 1) *
                ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ≤
                ENNReal.ofReal (pr_q α (x - y)) +
                  ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) := by
              intro y
              have hAy1 := hAy y
              have hqnn : 0 ≤ pr_q α (x - y) := pr_q_nonneg α _
              calc (ENNReal.ofReal (pr_q α (x - y)) + 1) *
                    ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))
                  = ENNReal.ofReal (pr_q α (x - y)) *
                      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) +
                      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) := by ring
                _ ≤ ENNReal.ofReal (pr_q α (x - y)) +
                      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) := by
                    have h1 : ENNReal.ofReal (pr_q α (x - y)) *
                        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ≤
                        ENNReal.ofReal (pr_q α (x - y)) := by
                      calc ENNReal.ofReal (pr_q α (x - y)) *
                            ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))
                          ≤ ENNReal.ofReal (pr_q α (x - y)) * 1 :=
                            mul_le_mul_of_nonneg_left hAy1 bot_le
                        _ = ENNReal.ofReal (pr_q α (x - y)) := mul_one _
                    exact add_le_add h1 le_rfl
            calc ∫⁻ y : Pos, (ENNReal.ofReal (pr_q α (x - y)) + 1) *
                  ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ∂(volume : Measure Pos)
                ≤ ∫⁻ y : Pos, (ENNReal.ofReal (pr_q α (x - y)) +
                    ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))) ∂(volume : Measure Pos) :=
                  lintegral_mono hpt
              _ = (∫⁻ y : Pos, ENNReal.ofReal (pr_q α (x - y)) ∂(volume : Measure Pos)) +
                    ∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))
                      ∂(volume : Measure Pos) := by
                  rw [lintegral_add_left' hqmeas.aemeasurable]
              _ = ENNReal.ofReal Q + ENNReal.ofReal IA := by
                  congr 1
                  · rw [lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
                      (fun y : Pos => ENNReal.ofReal (pr_q α y)) x]
                    exact (ofReal_integral_eq_lintegral_ofReal hqI
                      (Filter.Eventually.of_forall fun y => pr_q_nonneg α y)).symm
                  · rw [← ofReal_integral_eq_lintegral_ofReal hAint
                      (Filter.Eventually.of_forall fun y => by positivity)]
          have hAfun : ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
              ∂(volume : Measure Pos) = ENNReal.ofReal IA := by
            rw [← ofReal_integral_eq_lintegral_ofReal hAint
              (Filter.Eventually.of_forall fun y => by positivity)]
          rw [hAfun]
          exact mul_le_mul_of_nonneg_right hfirst bot_le
      _ = ENNReal.ofReal ((Q + IA) * IA) := by
          rw [← ENNReal.ofReal_add hQ0 hIA0,
            ← ENNReal.ofReal_mul (add_nonneg hQ0 hIA0)]
  calc ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
      ≤ ENNReal.ofReal (Real.sqrt C0) *
          ∫⁻ w : Phase, (ENNReal.ofReal (pr_q α (x - w.1)) + 1) *
            ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase) := hstep
    _ ≤ ENNReal.ofReal (Real.sqrt C0) * ENNReal.ofReal ((Q + IA) * IA) :=
        mul_le_mul_of_nonneg_left hsecond bot_le
    _ = ENNReal.ofReal (Real.sqrt C0 * ((Q + IA) * IA)) := by
        rw [← ENNReal.ofReal_mul hsqrt_nonneg]

/-- Uniform bound `f_t ≤ M` with `M ≥ 1`. -/
theorem flat_value_le_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ M := by
  obtain ⟨C0, hC0, hC0b⟩ := h.schwartz.bound 0 16
  refine ⟨max C0 1, le_max_right _ _, fun t ht z => ?_⟩
  have hb := hC0b t ht z
  rw [norm_iteratedFDeriv_zero] at hb
  have hjb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hpow : 1 ≤ japaneseBracket z ^ (16 : ℕ) := one_le_pow₀ hjb1
  have hnorm : ‖f t z‖ ≤ C0 := by
    calc ‖f t z‖ = 1 * ‖f t z‖ := (one_mul _).symm
      _ ≤ japaneseBracket z ^ (16 : ℕ) * ‖f t z‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C0 := by simpa using hb
  have hnn := h.nonnegative t ht z
  have : f t z = ‖f t z‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact this.trans_le (hnorm.trans (le_max_left _ _))

/-- Uniform convolution bound against `f_t^{3/4}` (via `f_t^{1/2}` and `f_t ≤ M`). -/
theorem flat_conv_threeQuarter_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) ≤
        ENNReal.ofReal C := by
  obtain ⟨Ch, hCh, hChb⟩ := flat_conv_half_bound h hα
  obtain ⟨M, hM1, hM⟩ := flat_value_le_bound h
  have hM0 : 0 ≤ M := by linarith
  have hM14 : 0 ≤ M ^ (1 / 4 : ℝ) := Real.rpow_nonneg hM0 _
  refine ⟨M ^ (1 / 4 : ℝ) * Ch, mul_nonneg hM14 hCh, fun t ht x => ?_⟩
  have hpoint : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
      ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ≤
      ENNReal.ofReal (M ^ (1 / 4 : ℝ)) *
        (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := by
    intro w
    have hnn := h.nonnegative t ht w
    have hfM := hM t ht w
    have hle : (f t w) ^ (3 / 4 : ℝ) ≤
        M ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by
      by_cases hz : f t w = 0
      · rw [hz, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
      · have hpos : 0 < f t w := lt_of_le_of_ne hnn (Ne.symm hz)
        calc (f t w) ^ (3 / 4 : ℝ)
            = (f t w) ^ (1 / 2 : ℝ) * (f t w) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_add hpos]
                congr 1; norm_num
          _ ≤ (f t w) ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hnn hfM (by norm_num)) (Real.rpow_nonneg hnn _)
          _ = M ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by ring
    calc ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ))
        ≤ ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal (M ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) bot_le
      _ = ENNReal.ofReal (M ^ (1 / 4 : ℝ)) *
            (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := by
          rw [ENNReal.ofReal_mul hM14]
          ring
  calc ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, ENNReal.ofReal (M ^ (1 / 4 : ℝ)) *
          (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (M ^ (1 / 4 : ℝ)) *
          ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) := by
        rw [lintegral_const_mul' (ENNReal.ofReal (M ^ (1 / 4 : ℝ)))
          (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (M ^ (1 / 4 : ℝ)) * ENNReal.ofReal Ch :=
        mul_le_mul_of_nonneg_left (hChb t ht x) bot_le
    _ = ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Ch) := by
        rw [← ENNReal.ofReal_mul hM14]

/-- `ofReal (spatialDensity f t y)` as a velocity lintegral. -/
lemma flat_spatialDensity_ofReal {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (y : Pos) :
    ENNReal.ofReal (spatialDensity f t y) =
      ∫⁻ v : Pos, ENNReal.ofReal (f t (y, v)) ∂(volume : Measure Pos) := by
  have hint := h.classical.spatialDensity_integrable t ht y
  have hnn : 0 ≤ᵐ[volume] fun v : Pos => f t (y, v) :=
    Filter.Eventually.of_forall fun v => h.nonnegative t ht (y, v)
  unfold spatialDensity
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

/-- Uniform boundedness of the Riesz field on a flat profile. -/
theorem flat_field_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ C := by
  obtain ⟨Ch, hCh, hChb⟩ := flat_conv_half_bound h hα
  obtain ⟨M, hM1, hM⟩ := flat_value_le_bound h
  have hM0 : 0 ≤ M := by linarith
  have hM12 : 0 ≤ M ^ (1 / 2 : ℝ) := Real.rpow_nonneg hM0 _
  refine ⟨M ^ (1 / 2 : ℝ) * Ch, mul_nonneg hM12 hCh, fun t ht x => ?_⟩
  -- lintegral representation of the norm of the field
  have hKmeas : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x - y)‖) :=
    ENNReal.measurable_ofReal.comp
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm
  have hfield_norm_le : ‖rieszField α f t x‖ ≤
      ∫ y : Pos, spatialDensity f t y * ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) := by
    unfold rieszField
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ ?_ (fun y => ?_)
    · exact (h.classical.field_integrable t ht x).norm
    · refine (h.classical.field_integrable t ht x).norm.congr ?_
      filter_upwards with y
      have hρ0 : 0 ≤ spatialDensity f t y :=
        integral_nonneg fun v => h.nonnegative t ht (y, v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    · have hρ0 : 0 ≤ spatialDensity f t y :=
        integral_nonneg fun v => h.nonnegative t ht (y, v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
  have hlint : ENNReal.ofReal (∫ y : Pos, spatialDensity f t y * ‖rieszKernel α (x - y)‖) ≤
      ENNReal.ofReal (M ^ (1 / 2 : ℝ) * Ch) := by
    have hIntProd : Integrable (fun y : Pos =>
        spatialDensity f t y * ‖rieszKernel α (x - y)‖) (volume : Measure Pos) := by
      have h1 := (h.classical.field_integrable t ht x).norm
      refine h1.congr ?_
      filter_upwards with y
      have hρ0 : 0 ≤ spatialDensity f t y :=
        integral_nonneg fun v => h.nonnegative t ht (y, v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    have hnn : 0 ≤ᵐ[volume] fun y : Pos =>
        spatialDensity f t y * ‖rieszKernel α (x - y)‖ := by
      filter_upwards with y
      have hρ0 : 0 ≤ spatialDensity f t y :=
        integral_nonneg fun v => h.nonnegative t ht (y, v)
      exact mul_nonneg hρ0 (norm_nonneg _)
    rw [ofReal_integral_eq_lintegral_ofReal hIntProd hnn]
    have hrew : ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity f t y * ‖rieszKernel α (x - y)‖)
        ∂(volume : Measure Pos) =
        ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
          ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase) := by
      calc ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity f t y * ‖rieszKernel α (x - y)‖)
            ∂(volume : Measure Pos)
          = ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity f t y) *
              ENNReal.ofReal ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) := by
            refine lintegral_congr fun y => ?_
            exact ENNReal.ofReal_mul (integral_nonneg fun v => h.nonnegative t ht (y, v))
        _ = ∫⁻ y : Pos, (∫⁻ v : Pos, ENNReal.ofReal (f t (y, v)) ∂(volume : Measure Pos)) *
              ENNReal.ofReal ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) := by
            refine lintegral_congr fun y => ?_
            rw [flat_spatialDensity_ofReal h ht y]
        _ = ∫⁻ y : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f t (y, v)) *
              ENNReal.ofReal ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos)
              ∂(volume : Measure Pos) := by
            refine lintegral_congr fun y => ?_
            exact (lintegral_mul_const'' _ (flat_density_measurable h ht |> fun hm =>
              (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
        _ = ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
              ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase) := by
            have hprodmeas : Measurable (fun w : Phase =>
                ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) := by
              exact (flat_density_measurable h ht).mul
                (ENNReal.measurable_ofReal.comp
                  (((pr_rieszKernel_measurable α).comp
                    (measurable_const.sub measurable_fst)).norm))
            rw [Measure.volume_eq_prod]
            simpa [Function.comp_def, Function.uncurry] using
              (lintegral_prod (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
                (fun w : Phase => ENNReal.ofReal (f t w) *
                  ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) hprodmeas.aemeasurable).symm
    rw [hrew]
    have hf_bound : ∀ w : Phase, ENNReal.ofReal (f t w) ≤
        ENNReal.ofReal (M ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
      intro w
      have hnn := h.nonnegative t ht w
      have hle : f t w ≤ M ^ (1 / 2 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by
        by_cases hz : f t w = 0
        · rw [hz, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero]
        · have hpos : 0 < f t w := lt_of_le_of_ne hnn (Ne.symm hz)
          have hleM := hM t ht w
          calc f t w = (f t w) ^ (1 / 2 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hpos]
                congr 1; norm_num
            _ ≤ M ^ (1 / 2 : ℝ) * (f t w) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hnn hleM (by norm_num)) (Real.rpow_nonneg hnn _)
      rw [show ENNReal.ofReal (M ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) =
            ENNReal.ofReal (M ^ (1 / 2 : ℝ) * (f t w) ^ (1 / 2 : ℝ)) by
          rw [ENNReal.ofReal_mul hM12]]
      exact ENNReal.ofReal_le_ofReal hle
    calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
          ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, (ENNReal.ofReal (M ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) *
            ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase) := by
          refine lintegral_mono fun w => ?_
          exact mul_le_mul_of_nonneg_right (hf_bound w) bot_le
      _ = ENNReal.ofReal (M ^ (1 / 2 : ℝ)) *
            ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) := by
          have heq : (fun w : Phase => (ENNReal.ofReal (M ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) *
              ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) =
              fun w : Phase => ENNReal.ofReal (M ^ (1 / 2 : ℝ)) *
                (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
                  ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := by
            funext w; ring
          rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (M ^ (1 / 2 : ℝ)) * ENNReal.ofReal Ch :=
          mul_le_mul_of_nonneg_left (hChb t ht x) bot_le
      _ = ENNReal.ofReal (M ^ (1 / 2 : ℝ) * Ch) := by
          rw [← ENNReal.ofReal_mul hM12]
  have hnorm_le : ‖rieszField α f t x‖ ≤ ∫ y : Pos,
      spatialDensity f t y * ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) := hfield_norm_le
  have hOf : ENNReal.ofReal ‖rieszField α f t x‖ ≤
      ENNReal.ofReal (M ^ (1 / 2 : ℝ) * Ch) := by
    refine le_trans ?_ hlint
    exact ENNReal.ofReal_le_ofReal hnorm_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM12 hCh)).mp hOf

/-- Weighted row bound of the physical force kernel against `f_t dz`. -/
theorem flat_force_weighted_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1) - rieszField α f t x‖ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤ ENNReal.ofReal C := by
  obtain ⟨Ck, hCk, hCkb⟩ := flat_conv_threeQuarter_bound h hα
  obtain ⟨CE, hCE0, hCEb⟩ := flat_field_bounded h hα
  obtain ⟨Cint, hCint, hCintb⟩ := flat_value_rpow_integrable h (p := 3 / 4) (by norm_num)
  refine ⟨Ck + CE * Cint, add_nonneg hCk (mul_nonneg hCE0 hCint), fun t ht x => ?_⟩
  let F : Phase → Pos := fun w => rieszKernel α (x - w.1) - rieszField α f t x
  have hFmeas : Measurable F := by
    have h1 : Measurable (fun w : Phase => rieszKernel α (x - w.1)) :=
      (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
    have h2 : Measurable (fun _ : Phase => rieszField α f t x) := measurable_const
    have hsub := h1.sub h2
    convert hsub using 2
  have hGmeas : Measurable (fun w : Phase =>
      ENNReal.ofReal ‖F w‖ * ENNReal.ofReal (flatWeight f t w)) := by
    have hfw : Measurable (fun w : Phase => flatWeight f t w) :=
      flatWeight_measurable t (h.schwartz.contDiff t ht).continuous
    exact (ENNReal.measurable_ofReal.comp hFmeas.norm).mul
      (ENNReal.measurable_ofReal.comp hfw)
  have hstep1 : ∫⁻ w : Phase, ENNReal.ofReal ‖F w‖ *
      ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) =
      ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖F w‖ ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h ht) hGmeas]
    refine lintegral_congr fun w => ?_
    have hnn := h.nonnegative t ht w
    have hmul := flatWeight_mul (f := f) (t := t) w hnn
    have hoth : ENNReal.ofReal (flatWeight f t w) * ENNReal.ofReal (f t w) =
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (le_of_lt (flatWeight_pos f t w hnn)), hmul]
    calc ENNReal.ofReal (f t w) * (ENNReal.ofReal ‖F w‖ *
          ENNReal.ofReal (flatWeight f t w))
        = ENNReal.ofReal ‖F w‖ *
            (ENNReal.ofReal (flatWeight f t w) * ENNReal.ofReal (f t w)) := by ring
      _ = ENNReal.ofReal ‖F w‖ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by rw [hoth]
      _ = ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) * ENNReal.ofReal ‖F w‖ := by ring
  change ∫⁻ w : Phase, ENNReal.ofReal ‖F w‖ *
    ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤ ENNReal.ofReal (Ck + CE * Cint)
  rw [hstep1]
  have hstep2 : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
      ENNReal.ofReal ‖F w‖ ∂(volume : Measure Phase) ≤
      ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal ‖rieszField α f t x‖)
        ∂(volume : Measure Phase) := by
    refine lintegral_mono fun w => ?_
    have hnnf : 0 ≤ (f t w) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (h.nonnegative t ht w) _
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    calc ENNReal.ofReal ‖F w‖
        ≤ ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ + ‖rieszField α f t x‖) :=
          ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      _ = ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal ‖rieszField α f t x‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
  refine hstep2.trans ?_
  have hmeas34 : Measurable (fun w : Phase => ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((h.schwartz.contDiff t ht).continuous.rpow_const
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 4))).measurable
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) :=
    ENNReal.measurable_ofReal.comp
      (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm)
  have hsplit : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
      (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal ‖rieszField α f t x‖)
      ∂(volume : Measure Phase) =
      (∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase)) +
      ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖rieszField α f t x‖ ∂(volume : Measure Phase) := by
    have hpt : (fun w : Phase => ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal ‖rieszField α f t x‖)) =
        fun w : Phase => ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
          ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ +
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) * ENNReal.ofReal ‖rieszField α f t x‖ := by
      funext w; ring
    rw [hpt]
    exact lintegral_add_left'
      (f := fun w : Phase => ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖rieszKernel α (x - w.1)‖)
      (g := fun w : Phase => ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖rieszField α f t x‖)
      (hmeas34.mul hmeasK).aemeasurable
  rw [hsplit]
  have hI1 : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
      ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase) ≤
      ENNReal.ofReal Ck := by
    calc ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
          ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase)
        = ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) := by
          exact lintegral_congr fun w => by ring
      _ ≤ ENNReal.ofReal Ck := hCkb t ht x
  have hI2 : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
      ENNReal.ofReal ‖rieszField α f t x‖ ∂(volume : Measure Phase) ≤
      ENNReal.ofReal (CE * Cint) := by
    rw [lintegral_mul_const'' _ hmeas34.aemeasurable]
    have hint34 := hCintb t ht
    have hnn34 : 0 ≤ᵐ[volume] fun w : Phase => (f t w) ^ (3 / 4 : ℝ) :=
      Filter.Eventually.of_forall fun w => Real.rpow_nonneg (h.nonnegative t ht w) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint34.1 hnn34]
    have hE := hCEb t ht x
    calc ENNReal.ofReal (∫ w : Phase, (f t w) ^ (3 / 4 : ℝ)) *
          ENNReal.ofReal ‖rieszField α f t x‖
        ≤ ENNReal.ofReal Cint * ENNReal.ofReal CE :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hint34.2)
            (ENNReal.ofReal_le_ofReal hE) bot_le bot_le
      _ = ENNReal.ofReal (Cint * CE) := by
          rw [← ENNReal.ofReal_mul hCint]
      _ = ENNReal.ofReal (CE * Cint) := by rw [mul_comm Cint CE]
  calc (∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase)) +
        ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal ‖rieszField α f t x‖ ∂(volume : Measure Phase)
      ≤ ENNReal.ofReal Ck + ENNReal.ofReal (CE * Cint) := add_le_add hI1 hI2
    _ = ENNReal.ofReal (Ck + CE * Cint) := by
        rw [← ENNReal.ofReal_add hCk (mul_nonneg hCE0 hCint)]

/-- Pointwise control `f_t |ψ_t| ≤ ‖D f_t‖`. -/
theorem flat_fderiv_score_le {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f t z * ‖velocityScore f t z‖ ≤ ‖fderiv ℝ (f t) z‖ := by
  by_cases hz : f t z = 0
  · rw [hz, zero_mul]
    exact norm_nonneg _
  · have hinner := flat_score_inner h ht z (velocityScore f t z)
    rw [real_inner_self_eq_norm_sq] at hinner
    have hle : |fderiv ℝ (f t) z (((0 : Pos), velocityScore f t z) : Phase)| ≤
        ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := by
      have hvec : ‖(((0 : Pos), velocityScore f t z) : Phase)‖ =
          ‖velocityScore f t z‖ := by simp [Prod.norm_def]
      have := ContinuousLinearMap.le_opNorm (fderiv ℝ (f t) z)
        (((0 : Pos), velocityScore f t z) : Phase)
      rwa [hvec] at this
    have hnonneg : 0 ≤ f t z * ‖velocityScore f t z‖ :=
      mul_nonneg (h.nonnegative t ht z) (norm_nonneg _)
    have hle2 : f t z * ‖velocityScore f t z‖ * ‖velocityScore f t z‖ ≤
        ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := by
      calc f t z * ‖velocityScore f t z‖ * ‖velocityScore f t z‖
          = f t z * ‖velocityScore f t z‖ ^ 2 := by ring
        _ = fderiv ℝ (f t) z (0, velocityScore f t z) := hinner
        _ ≤ |fderiv ℝ (f t) z (0, velocityScore f t z)| := by
              rw [abs_of_nonneg]
              rw [← hinner]
              exact mul_nonneg (h.nonnegative t ht z) (sq_nonneg _)
        _ ≤ ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := hle
    by_cases hψ : ‖velocityScore f t z‖ = 0
    · rw [hψ, mul_zero]
      exact norm_nonneg _
    · have hψpos : 0 < ‖velocityScore f t z‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ)
      exact (mul_le_mul_iff_of_pos_right hψpos).mp hle2

/-- Force-kernel volume integral against `f_t^{1/2}`. -/
theorem flat_force_half_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1) - rieszField α f t x‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
        ENNReal.ofReal C := by
  obtain ⟨Ck, hCk, hCkb⟩ := flat_conv_half_bound h hα
  obtain ⟨CE, hCE0, hCEb⟩ := flat_field_bounded h hα
  obtain ⟨Cint, hCint, hCintb⟩ := flat_value_rpow_integrable h (p := 1 / 2) (by norm_num)
  refine ⟨Ck + CE * Cint, add_nonneg hCk (mul_nonneg hCE0 hCint), fun t ht x => ?_⟩
  let F : Phase → Pos := fun w => rieszKernel α (x - w.1) - rieszField α f t x
  have hmono : ∀ w : Phase, ENNReal.ofReal ‖F w‖ *
      ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
      ENNReal.ofReal ‖rieszField α f t x‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
    intro w
    have hle : ENNReal.ofReal ‖F w‖ ≤
        ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal ‖rieszField α f t x‖ := by
      have h1 : ‖F w‖ ≤ ‖rieszKernel α (x - w.1)‖ + ‖rieszField α f t x‖ := norm_sub_le _ _
      calc ENNReal.ofReal ‖F w‖
          ≤ ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ + ‖rieszField α f t x‖) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal ‖rieszField α f t x‖ :=
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    calc ENNReal.ofReal ‖F w‖ * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
        ≤ (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ +
            ENNReal.ofReal ‖rieszField α f t x‖) *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hle bot_le
      _ = _ := by ring
  have hmeas_half : Measurable (fun w : Phase => ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((h.schwartz.contDiff t ht).continuous.rpow_const
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).measurable
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) :=
    ENNReal.measurable_ofReal.comp
      (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm)
  calc ∫⁻ w : Phase, ENNReal.ofReal ‖F w‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal ‖rieszField α f t x‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hmono
    _ = (∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) +
        ∫⁻ w : Phase, ENNReal.ofReal ‖rieszField α f t x‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) := by
        exact lintegral_add_left'
          (f := fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
          (g := fun w : Phase => ENNReal.ofReal ‖rieszField α f t x‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
          (hmeasK.mul hmeas_half).aemeasurable
    _ ≤ ENNReal.ofReal Ck + ENNReal.ofReal (CE * Cint) := by
        refine add_le_add (hCkb t ht x) ?_
        rw [lintegral_const_mul'' _ hmeas_half.aemeasurable]
        have hint12 := hCintb t ht
        have hnn12 : 0 ≤ᵐ[volume] fun w : Phase => (f t w) ^ (1 / 2 : ℝ) :=
          Filter.Eventually.of_forall fun w => Real.rpow_nonneg (h.nonnegative t ht w) _
        rw [← ofReal_integral_eq_lintegral_ofReal hint12.1 hnn12]
        have hE := hCEb t ht x
        calc ENNReal.ofReal ‖rieszField α f t x‖ *
              ENNReal.ofReal (∫ w : Phase, (f t w) ^ (1 / 2 : ℝ))
            ≤ ENNReal.ofReal CE * ENNReal.ofReal Cint :=
              mul_le_mul (ENNReal.ofReal_le_ofReal hE)
                (ENNReal.ofReal_le_ofReal hint12.2) bot_le bot_le
          _ = ENNReal.ofReal (CE * Cint) := by
              rw [← ENNReal.ofReal_mul hCE0]
    _ = ENNReal.ofReal (Ck + CE * Cint) := by
        rw [← ENNReal.ofReal_add hCk (mul_nonneg hCE0 hCint)]

/-- Force-kernel volume integral against `f_t^{1/2}`, with the field evaluated
in the integration variable (column orientation). -/
theorem flat_force_col_half_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
        ENNReal.ofReal C := by
  obtain ⟨Ck, hCk, hCkb⟩ := flat_conv_half_bound h hα
  obtain ⟨CE, hCE0, hCEb⟩ := flat_field_bounded h hα
  obtain ⟨Cint, hCint, hCintb⟩ := flat_value_rpow_integrable h (p := 1 / 2) (by norm_num)
  refine ⟨Ck + CE * Cint, add_nonneg hCk (mul_nonneg hCE0 hCint), fun t ht x => ?_⟩
  have hmono : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖ *
      ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
      ENNReal.ofReal CE * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
    intro w
    have hnormK : ‖rieszKernel α (w.1 - x)‖ = ‖rieszKernel α (x - w.1)‖ :=
      pr_norm_riesz_sub_comm α w.1 x
    have hle : ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖ ≤
        ‖rieszKernel α (x - w.1)‖ + CE := by
      calc ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖
          ≤ ‖rieszKernel α (w.1 - x)‖ + ‖rieszField α f t w.1‖ := norm_sub_le _ _
        _ ≤ ‖rieszKernel α (x - w.1)‖ + CE := by
            rw [hnormK]
            gcongr
            exact hCEb t ht w.1
    have hof : ENNReal.ofReal ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖ ≤
        ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal CE := by
      calc ENNReal.ofReal ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖
          ≤ ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ + CE) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal CE :=
            ENNReal.ofReal_add (norm_nonneg _) hCE0
    calc ENNReal.ofReal ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
        ≤ (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ + ENNReal.ofReal CE) *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hof bot_le
      _ = _ := by ring
  have hmeas_half : Measurable (fun w : Phase => ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((h.schwartz.contDiff t ht).continuous.rpow_const
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).measurable
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) :=
    ENNReal.measurable_ofReal.comp
      (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm)
  calc ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - x) - rieszField α f t w.1‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal CE * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
          ∂(volume : Measure Phase) :=
        lintegral_mono hmono
    _ = (∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) +
        ∫⁻ w : Phase, ENNReal.ofReal CE *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) := by
        exact lintegral_add_left'
          (f := fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
          (g := fun w : Phase => ENNReal.ofReal CE *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
          (hmeasK.mul hmeas_half).aemeasurable
    _ ≤ ENNReal.ofReal Ck + ENNReal.ofReal (CE * Cint) := by
        refine add_le_add (hCkb t ht x) ?_
        rw [lintegral_const_mul'' _ hmeas_half.aemeasurable]
        have hint12 := hCintb t ht
        have hnn12 : 0 ≤ᵐ[volume] fun w : Phase => (f t w) ^ (1 / 2 : ℝ) :=
          Filter.Eventually.of_forall fun w => Real.rpow_nonneg (h.nonnegative t ht w) _
        rw [← ofReal_integral_eq_lintegral_ofReal hint12.1 hnn12]
        calc ENNReal.ofReal CE * ENNReal.ofReal (∫ w : Phase, (f t w) ^ (1 / 2 : ℝ))
            ≤ ENNReal.ofReal CE * ENNReal.ofReal Cint :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hint12.2) bot_le
          _ = ENNReal.ofReal (CE * Cint) := by
              rw [← ENNReal.ofReal_mul hCE0]
    _ = ENNReal.ofReal (Ck + CE * Cint) := by
        rw [← ENNReal.ofReal_add hCk (mul_nonneg hCE0 hCint)]

end RieszChaos.FlatM4
