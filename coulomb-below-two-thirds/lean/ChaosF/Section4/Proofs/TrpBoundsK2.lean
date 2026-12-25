module
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.PrcPairA
public import ChaosF.Level1.Proofs.ShellDerivative

/-! # `triple_sum_test`: helpers for the mean kernel bound `trp_meanK` (K2, prefix `trp_`)

The spatial integral of the truncated power `ψ_α(u) = ‖u‖^{-α}` on the ball of radius `3`,
its transport by the mark law, and the pointwise bound of `trpM` by `ψ_{3-δ}`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The truncated power `ψ_α(u) = ‖u‖^{-α}` on the open ball of radius `3`, `0` outside. -/
noncomputable def trpPsi (α : ℝ) (u : Pos) : ℝ := if ‖u‖ < 3 then ‖u‖ ^ (-α) else 0

lemma trpPsi_nonneg (α : ℝ) (u : Pos) : 0 ≤ trpPsi α u := by
  unfold trpPsi
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

lemma trpPsi_meas (α : ℝ) : Measurable (trpPsi α) := by
  unfold trpPsi
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact measurable_norm.pow_const _

/-- The ball integral of the truncated power, uniformly in the centre. -/
lemma trpPsi_ball {α : ℝ} (h0 : 0 < α) (h3 : α < 3) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Pos, ∫⁻ q, ENNReal.ofReal (trpPsi α (x - q)) ≤ ENNReal.ofReal c := by
  obtain ⟨c, hc0, hc⟩ := ball_rpow_le h0 h3
  have hp : (0 : ℝ) ≤ (3 : ℝ) ^ (3 - α) := by positivity
  refine ⟨c * 3 ^ (3 - α), mul_nonneg hc0 hp, fun x => ?_⟩
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) x
  have e1 : ∫⁻ q, ENNReal.ofReal (trpPsi α (x - q)) = ∫⁻ u, ENNReal.ofReal (trpPsi α u) :=
    hmp.lintegral_comp (ENNReal.measurable_ofReal.comp (trpPsi_meas α))
  have e2 : ∀ u : Pos, ENNReal.ofReal (trpPsi α u) =
      (Metric.ball (0 : Pos) 3).indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-α))) u := by
    intro u
    unfold trpPsi
    by_cases h : ‖u‖ < 3
    · have hm : u ∈ Metric.ball (0 : Pos) 3 := by rw [Metric.mem_ball, dist_zero_right]; exact h
      rw [if_pos h, indicator_of_mem hm]
    · have hm : u ∉ Metric.ball (0 : Pos) 3 := by rw [Metric.mem_ball, dist_zero_right]; exact h
      rw [if_neg h, indicator_of_notMem hm, ENNReal.ofReal_zero]
  rw [e1, lintegral_congr e2, lintegral_indicator measurableSet_ball]
  exact hc 3 (by norm_num)

/-- The density of the phase law is continuous in the phase, at each time of the window. -/
lemma trp_slice_cont {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => f t z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have h2 : ContinuousOn (fun z : Phase => f t z) univ :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun z _ => ⟨ht, mem_univ z⟩)
  exact continuousOn_univ.mp h2

/-- The spatial marginal of the mark law at a time of the window is at most `ρ` times
the Lebesgue measure: `∫ G(x) dμ_t ≤ ρ ∫ G`, for the truncated power `ψ_α(x - ·)`. -/
lemma trp_spatial {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (α : ℝ) (x : Pos) :
    ∫⁻ p, ENNReal.ofReal (trpPsi α (x - p.1)) ∂(RepulsiveChaos.markLaw f t) ≤
      ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf) * ∫⁻ q, ENNReal.ofReal (trpPsi α (x - q)) := by
  have hR := hf.toRepulsive
  have hcont := trp_slice_cont hf ht
  have hmf : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hmg : Measurable (fun p : Phase => ENNReal.ofReal (trpPsi α (x - p.1))) :=
    ENNReal.measurable_ofReal.comp ((trpPsi_meas α).comp (measurable_const.sub measurable_fst))
  have hslice : ∀ a : Pos, ∫⁻ b, ENNReal.ofReal (f t (a, b)) ≤ ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf) := by
    intro a
    have hcb : Continuous (fun b : Pos => f t (a, b)) := hcont.comp (continuous_const.prodMk continuous_id)
    have hint : Integrable (fun b : Pos => f t (a, b)) := by
      refine Integrable.mono' ((CoulombCutoff.integrable_exp_neg_const_mul_norm hR.c_pos).const_mul Cf)
        hcb.aestronglyMeasurable (Filter.Eventually.of_forall fun b => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hR.positive t ht (a, b))]
      have h := (RepulsiveChaos.density_bound hR ht (a, b)).2
      dsimp only at h
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR.C_pos.le)
      nlinarith [norm_nonneg a, hR.c_pos, norm_nonneg b]
    have hsp := RepulsiveChaos.spatial_le hR ht a
    unfold CoulombCutoff.spatialDensity at hsp
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun b => (hR.positive t ht _).le)]
    exact ENNReal.ofReal_le_ofReal hsp
  unfold RepulsiveChaos.markLaw CoulombCutoff.initialMeasure
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure Phase) hmf hmg, Measure.volume_eq_prod,
    lintegral_prod]
  swap
  · exact (hmf.mul hmg).aemeasurable
  calc ∫⁻ a, ∫⁻ b, (ENNReal.ofReal (f t (a, b)) * ENNReal.ofReal (trpPsi α (x - a)))
      = ∫⁻ a, (∫⁻ b, ENNReal.ofReal (f t (a, b))) * ENNReal.ofReal (trpPsi α (x - a)) := by
        refine lintegral_congr fun a => ?_
        rw [lintegral_mul_const]
        exact (ENNReal.measurable_ofReal.comp (hcont.comp (continuous_const.prodMk continuous_id)).measurable)
    _ ≤ ∫⁻ a, ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf) * ENNReal.ofReal (trpPsi α (x - a)) :=
        lintegral_mono fun a => mul_le_mul_of_nonneg_right (hslice a) zero_le
    _ = ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf) * ∫⁻ q, ENNReal.ofReal (trpPsi α (x - q)) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((trpPsi_meas α).comp (measurable_const.sub measurable_id)))

/-- The pointwise bound of the kernel by the truncated power `ψ_{3-δ}` of the position difference. -/
lemma trp_kern_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (K : Pos → Pos)
    (g : Phase → Phase → ℝ) (CK δ : ℝ) (hK : TrpKernel (E.ε N) CK K) (hC : 0 ≤ CK) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < E.ε N) (hε1 : E.ε N ≤ 1) (hg : ∀ z z', |g z z'| ≤ 1) (t : ℝ) (z w : Phase) :
    ‖trpM I E χ K back g t z w‖ ≤ (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) *
      trpPsi (3 - δ) ((I.path E back (ro_cl (I.from' back) (I.to' back) t) z).1 -
        (I.path E back (ro_cl (I.from' back) (I.to' back) t) w).1) := by
  have hτ : ro_cl (I.from' back) (I.to' back) t ∈ paddedWindow E.T pad :=
    RepulsiveChaos.stop_padded hE.data.toRepulsive (trp_clamp_mem ht back t).2
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hcoef : 0 ≤ |charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ)) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (mul_nonneg hC (Real.rpow_nonneg hε.le _))
  have hψ0 : ∀ u : Pos, 0 ≤ trpPsi (3 - δ) u := fun u => trpPsi_nonneg _ u
  unfold trpM
  dsimp only
  set τ := ro_cl (I.from' back) (I.to' back) t with hτdef
  set x := I.path E back τ z with hxdef
  set y := I.path E back τ w with hydef
  have hs : ‖score E.f τ x - score E.f τ y‖ ≤ 2 * Cf := by
    refine (norm_sub_le _ _).trans ?_
    linarith [RepulsiveChaos.shell_score_norm_le hE.data.toRepulsive hτ x,
      RepulsiveChaos.shell_score_norm_le hE.data.toRepulsive hτ y]
  rcases (norm_nonneg (x.1 - y.1)).lt_or_eq with hpos | h0
  · by_cases h2 : 2 < ‖x.1 - y.1‖
    · rw [trp_deriv_far hK h2]
      simp only [ContinuousLinearMap.comp_zero, smul_zero, norm_zero]
      exact mul_nonneg hcoef (hψ0 _)
    · have hu3 : ‖x.1 - y.1‖ < 3 := by linarith [not_lt.mp h2]
      have hψ : trpPsi (3 - δ) (x.1 - y.1) = ‖x.1 - y.1‖ ^ (-(3 - δ)) := by
        unfold trpPsi; rw [if_pos hu3]
      rw [hψ]
      have hx0 : x.1 - y.1 ≠ 0 := norm_pos_iff.1 hpos
      have hD := (trp_deriv hK hC hε hε1 hx0).2 δ hδ hδ1
      have hθ : |1 - χ (‖x.1 - y.1‖ / trpRs E N)| ≤ 1 := by
        have h := hχ.range (‖x.1 - y.1‖ / trpRs E N)
        rw [abs_le]; constructor <;> linarith [h.1, h.2]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq]
      have hL : ‖(innerSL ℝ (score E.f τ x - score E.f τ y)).comp (fderiv ℝ K (x.1 - y.1))‖ ≤
          (2 * Cf) * (CK * (E.ε N) ^ (-δ) * ‖x.1 - y.1‖ ^ (-(3 - δ))) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ hD (norm_nonneg _) (by positivity))
        rw [innerSL_apply_norm]; exact hs
      have hA : |g z w| * (charge N * |1 - χ (‖x.1 - y.1‖ / trpRs E N)|) ≤ charge N := by
        calc |g z w| * (charge N * |1 - χ (‖x.1 - y.1‖ / trpRs E N)|)
            ≤ 1 * (charge N * 1) := mul_le_mul (hg z w) (mul_le_mul_of_nonneg_left hθ hq)
              (mul_nonneg hq (abs_nonneg _)) zero_le_one
          _ = charge N := by ring
      refine (mul_le_mul hA hL (norm_nonneg _) hq).trans_eq ?_
      ring
  · have hu0 : x.1 - y.1 = 0 := norm_eq_zero.1 h0.symm
    have hχ1 : χ (‖x.1 - y.1‖ / trpRs E N) = 1 := by
      rw [← h0, zero_div]; exact hχ.inner 0 zero_le_one
    rw [hχ1]
    simp only [sub_self, mul_zero, zero_smul, norm_zero]
    exact mul_nonneg hcoef (hψ0 _)

/-- The mean of the kernel over the mark law, for one time and one mark, before the constants. -/
lemma trp_mean_bound {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (K : Pos → Pos)
    (g : Phase → Phase → ℝ) (CK δ c : ℝ) (hK : TrpKernel (E.ε N) CK K) (hC : 0 ≤ CK) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < E.ε N) (hε1 : E.ε N ≤ 1) (hg : ∀ z z', |g z z'| ≤ 1) (hc0 : 0 ≤ c)
    (hc : ∀ x : Pos, ∫⁻ q, ENNReal.ofReal (trpPsi (3 - δ) (x - q)) ≤ ENNReal.ofReal c) (t : ℝ) (z : Phase) :
    ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ≤
      (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * (RepulsiveChaos.rhoBound Cf cf * c) := by
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have hK0 : 0 ≤ |charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ)) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (mul_nonneg hC (Real.rpow_nonneg hε.le _))
  have hRnn : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf
  have hfrom : I.from' back ∈ paddedWindow E.T pad := by
    obtain ⟨hfa, -, -, -⟩ := price_step_ends ht back
    exact ⟨by linarith [hE.data.pad_pos, hfa.1], by linarith [hE.data.pad_pos, hfa.2]⟩
  have hτw : ro_cl (I.from' back) (I.to' back) t ∈ paddedWindow E.T pad :=
    RepulsiveChaos.stop_padded hE.data.toRepulsive (trp_clamp_mem ht back t).2
  obtain ⟨hYc, hmap⟩ := coarse_reference_transport hE.data hE.flow hfrom hτw
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  set τ := ro_cl (I.from' back) (I.to' back) t with hτ
  set Y : Phase → Phase := fun w => I.path E back τ w with hY
  set x := I.path E back τ z with hx
  set G : Phase → ℝ := fun p => trpPsi (3 - δ) (x.1 - p.1) with hG
  have hYm : Measurable Y := hYc.measurable
  have hGm : Measurable G := (trpPsi_meas _).comp (measurable_const.sub measurable_fst)
  have hmapY : μ.map Y = RepulsiveChaos.markLaw E.f τ := hmap
  have hGl : ∫⁻ p, ENNReal.ofReal (G p) ∂(RepulsiveChaos.markLaw E.f τ) ≤
      ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf * c) := by
    refine (trp_spatial hE.data hτw (3 - δ) x.1).trans ?_
    calc ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf) * ∫⁻ q, ENNReal.ofReal (trpPsi (3 - δ) (x.1 - q))
        ≤ ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf) * ENNReal.ofReal c :=
          mul_le_mul_of_nonneg_left (hc x.1) zero_le
      _ = ENNReal.ofReal (RepulsiveChaos.rhoBound Cf cf * c) := (ENNReal.ofReal_mul hRnn).symm
  have hGi : Integrable G (RepulsiveChaos.markLaw E.f τ) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => trpPsi_nonneg _ _)]
    exact lt_of_le_of_lt hGl ENNReal.ofReal_lt_top
  have hGi' : Integrable (fun w => G (Y w)) μ := by
    have h1 : Integrable G (μ.map Y) := by rw [hmapY]; exact hGi
    exact (integrable_map_measure hGm.aestronglyMeasurable hYm.aemeasurable).mp h1
  have hpt : ∀ w, ‖trpM I E χ K back g t z w‖ ≤
      (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * G (Y w) :=
    fun w => trp_kern_le hE I ht χ hχ back K g CK δ hK hC hδ hδ1 hε hε1 hg t z w
  have hint : ∫ w, ‖trpM I E χ K back g t z w‖ ∂μ ≤ ∫ w, (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * G (Y w) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) (hGi'.const_mul _) (ae_of_all _ hpt)
  have hfin : ∫ p, G p ∂(RepulsiveChaos.markLaw E.f τ) ≤ RepulsiveChaos.rhoBound Cf cf * c := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => trpPsi_nonneg _ _) hGm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hRnn hc0) hGl
  have hpush : ∫ w, G (Y w) ∂μ = ∫ p, G p ∂(RepulsiveChaos.markLaw E.f τ) := by
    rw [← hmapY, integral_map hYm.aemeasurable hGm.aestronglyMeasurable]
  calc ∫ w, ‖trpM I E χ K back g t z w‖ ∂μ
      ≤ ∫ w, (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * G (Y w) ∂μ := hint
    _ = (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * ∫ w, G (Y w) ∂μ := integral_const_mul _ _
    _ = (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * ∫ p, G p ∂(RepulsiveChaos.markLaw E.f τ) := by
        rw [hpush]
    _ ≤ (|charge N| * (2 * Cf) * (CK * (E.ε N) ^ (-δ))) * (RepulsiveChaos.rhoBound Cf cf * c) :=
        mul_le_mul_of_nonneg_left hfin hK0

end ChaosF.Proofs
