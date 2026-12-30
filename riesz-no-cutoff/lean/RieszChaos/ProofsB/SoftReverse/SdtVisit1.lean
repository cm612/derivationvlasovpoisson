module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The one-time visit bound (prefix `sdt_`)

Density bound of the profile at each time, continuity of the flows, and the one-time bound
`μ{z' : ‖X_s(z,z')‖ ≤ a} ≤ C a³` for `μ = vlasovMeasure g 0`, pushed to time `s` by the frame. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- The Japanese bracket dominates `1 + ‖v‖` up to a factor `2`. -/
lemma sdt_bracket_ge (z : Phase) : 1 + ‖z.2‖ ≤ 2 * japaneseBracket z := by
  have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
    unfold japaneseBracket
    rw [Real.sq_sqrt (by linarith [phaseNormSq_nonneg z])]
  have h2 : ‖z.2‖ ^ 2 ≤ phaseNormSq z := by
    unfold phaseNormSq; nlinarith [sq_nonneg ‖z.1‖]
  have hb : 0 ≤ japaneseBracket z := Real.sqrt_nonneg _
  nlinarith [norm_nonneg z.2, sq_nonneg (1 + ‖z.2‖ - 2 * japaneseBracket z)]

/-- The density of the profile at each time on `[0,T]`: a uniform envelope in the velocity. -/
lemma sdt_density_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {t : ℝ}
    (ht : t ∈ softTimeInterval T) (z : Phase) :
    0 ≤ g t z ∧ g t z ≤ 2 ^ 14 * C * ((1 + ‖z.2‖) ^ 14)⁻¹ := by
  have hpos : 0 < g t z := hD.pos t ht z
  have hdec := hD.decay 0 (by norm_num) t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpos] at hdec
  have hb := sdt_bracket_ge z
  have hbpos : 0 < japaneseBracket z := by
    unfold japaneseBracket; apply Real.sqrt_pos.mpr; linarith [phaseNormSq_nonneg z]
  have hpow : (1 + ‖z.2‖) ^ 14 ≤ (2 * japaneseBracket z) ^ 14 :=
    pow_le_pow_left₀ (by positivity) hb 14
  have key : g t z * (1 + ‖z.2‖) ^ 14 ≤ 2 ^ 14 * C := by
    calc g t z * (1 + ‖z.2‖) ^ 14 ≤ g t z * (2 * japaneseBracket z) ^ 14 :=
          mul_le_mul_of_nonneg_left hpow hpos.le
      _ = 2 ^ 14 * (japaneseBracket z ^ 14 * g t z) := by ring
      _ ≤ 2 ^ 14 * C := mul_le_mul_of_nonneg_left hdec (by norm_num)
  refine ⟨hpos.le, ?_⟩
  have hpos14 : 0 < (1 + ‖z.2‖) ^ 14 := by positivity
  calc g t z = g t z * (1 + ‖z.2‖) ^ 14 * ((1 + ‖z.2‖) ^ 14)⁻¹ := by
        field_simp
    _ ≤ 2 ^ 14 * C * ((1 + ‖z.2‖) ^ 14)⁻¹ :=
        mul_le_mul_of_nonneg_right key (inv_nonneg.mpr hpos14.le)

/-- `(1+x)^{-14} = ((1+x)^14)⁻¹` for `x ≥ 0`. -/
lemma sdt_rpow_neg14 (x : ℝ) (hx : 0 ≤ x) : (1 + x) ^ (-(14:ℝ)) = ((1 + x) ^ 14)⁻¹ := by
  rw [Real.rpow_neg (by linarith), show (14:ℝ) = ((14:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- The velocity envelope `(1+‖v‖)^{-14}` has a finite integral on `Pos`. -/
lemma sdt_envelope_lintegral_lt_top :
    ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ))) < ⊤ := by
  have hfin : (Module.finrank ℝ Pos : ℝ) < 14 := by
    simp only [Pos, finrank_euclideanSpace_fin]; norm_num
  have hint := integrable_one_add_norm (μ := (volume : Measure Pos)) hfin
  exact hint.lintegral_lt_top

/-- The volume of a closed ball in `Pos`. -/
lemma sdt_volume_closedBall (y : Pos) {a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure Pos) (closedBall y a)
      = ENNReal.ofReal (a ^ 3) * (volume : Measure Pos) (ball (0:Pos) 1) := by
  rw [Measure.addHaar_closedBall _ y ha]
  simp [Pos, finrank_euclideanSpace_fin]

/-- Continuity of the forward flow at a fixed time, in the phase variable. -/
lemma sdt_flow_cont_fwd {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) {r : ℝ} (hr : r ∈ softTimeInterval T) :
    Continuous (fun w : Phase => Φ r 0 w) := by
  have h := hfr.contDiffOn.continuousOn
  have hmap : Continuous (fun w : Phase => (r, w)) := by fun_prop
  have hc : ContinuousOn (fun w : Phase => Φ r 0 w) Set.univ :=
    h.comp hmap.continuousOn (fun w _ => ⟨hr, Set.mem_univ w⟩)
  exact continuousOn_univ.mp hc

/-- Continuity of the backward flow at a fixed time, in the phase variable. -/
lemma sdt_flow_cont_bwd {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun w : Phase => Φ 0 s w) := by
  have h := hfr.contDiffOn_backward.continuousOn
  have hmap : Continuous (fun w : Phase => (s, w)) := by fun_prop
  have hc : ContinuousOn (fun w : Phase => Φ 0 s w) Set.univ :=
    h.comp hmap.continuousOn (fun w _ => ⟨hs, Set.mem_univ w⟩)
  exact continuousOn_univ.mp hc

/-- The position map `w ↦ position (Φ r s w)` is continuous for `r, s, 0 ∈ [0,T]`. -/
lemma sdt_pos_flow_cont {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) {r s : ℝ} (hr : r ∈ softTimeInterval T)
    (hs : s ∈ softTimeInterval T) (h0 : (0:ℝ) ∈ softTimeInterval T) :
    Continuous (fun w : Phase => position (Φ r s w)) := by
  have heq : (fun w : Phase => Φ r s w) = fun w : Phase => Φ r 0 (Φ 0 s w) := by
    funext w
    rw [hfr.composition r hr 0 h0 s hs w]
  have h1 := sdt_flow_cont_bwd hfr hs
  have h2 := sdt_flow_cont_fwd hfr hr
  have hc : Continuous (fun w : Phase => Φ r s w) := by
    rw [heq]; exact h2.comp h1
  unfold position
  exact continuous_fst.comp hc

/-- The one-time mass of a closed ball in position at time `t ∈ [0,T]`. -/
lemma sdt_mass_closedBall {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {t : ℝ}
    (ht : t ∈ softTimeInterval T) (y : Pos) {a : ℝ} (ha : 0 ≤ a) :
    vlasovMeasure g t {w : Phase | ‖y - position w‖ ≤ a} ≤
      (ENNReal.ofReal (a ^ 3) * (volume : Measure Pos) (ball (0:Pos) 1)) *
        (ENNReal.ofReal (2 ^ 14 * C) * ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ)))) := by
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  set A : Set Phase := {w : Phase | ‖y - position w‖ ≤ a} with hA_def
  have hAm : MeasurableSet A := by
    apply measurableSet_le _ measurable_const
    unfold position
    exact (measurable_const.sub measurable_fst).norm
  have hGm : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const _)
  have hF : ∀ w : Phase, ENNReal.ofReal (g t w)
      ≤ ENNReal.ofReal (2 ^ 14 * C) * ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(14:ℝ))) := by
    intro w
    obtain ⟨_, h2⟩ := sdt_density_bound hD ht w
    rw [← ENNReal.ofReal_mul (by positivity), sdt_rpow_neg14 _ (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h2
  rw [vlasovMeasure, withDensity_apply _ hAm]
  calc ∫⁻ w in A, ENNReal.ofReal (g t w)
      ≤ ∫⁻ w in A, ENNReal.ofReal (2 ^ 14 * C) * ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(14:ℝ))) :=
        lintegral_mono (fun w => hF w)
    _ = ∫⁻ w : Phase, A.indicator (fun w : Phase =>
          ENNReal.ofReal (2 ^ 14 * C) * ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(14:ℝ)))) w :=
        (lintegral_indicator hAm _).symm
    _ ≤ ∫⁻ w : Phase, (closedBall y a).indicator (fun _ => (1:ℝ≥0∞)) w.1 *
          (ENNReal.ofReal (2 ^ 14 * C) * ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(14:ℝ)))) := by
        apply lintegral_mono
        intro w
        dsimp only
        by_cases hw : w ∈ A
        · have hc : w.1 ∈ closedBall y a := by
            rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
            exact hw
          rw [Set.indicator_of_mem hw, Set.indicator_of_mem hc]
          simp
        · rw [Set.indicator_of_notMem hw]
          exact zero_le
    _ = (∫⁻ x : Pos, (closedBall y a).indicator (fun _ => (1:ℝ≥0∞)) x) *
          ∫⁻ v : Pos, ENNReal.ofReal (2 ^ 14 * C) * ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ))) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul (measurable_const.indicator measurableSet_closedBall).aemeasurable
          (measurable_const.mul hGm).aemeasurable
    _ = (ENNReal.ofReal (a ^ 3) * (volume : Measure Pos) (ball (0:Pos) 1)) *
          (ENNReal.ofReal (2 ^ 14 * C) * ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ)))) := by
        rw [lintegral_indicator_const measurableSet_closedBall, one_mul,
          sdt_volume_closedBall y ha, lintegral_const_mul _ hGm]

end RieszChaos.ProofsB
