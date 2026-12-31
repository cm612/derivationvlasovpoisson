module

public import RieszChaos.ProofsB.S2.S2QDiff
public import RieszChaos.ProofsB.S2.S2QCloseAux
public import RieszChaos.ProofsB.S2.S2Layer

/-!
# Volume-integral bound for the first conditional mean

We prove that for every `N ≥ 2`, valid radius `lval`, time `t` and mark `ξ`,
the integral against `f_t dz` of `|Q_l - K|` is `≤ C l^{1+d}`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 700000 in
lemma mix_Q_close_volume_bound
    {α : ℝ} {T : ℝ} {law : ℕ → ℝ → Phase → ℝ}
    (hnonneg : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ law N t z)
    (hmeasF : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, Measurable (law N t))
    (hdecay : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      law N t (x, v) ≤ Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        (∫ z : Phase, law N t z * ‖predictionQ α χ row N lval
              (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
            ∂(volume : Measure Phase))
          ≤ C * lval ^ (1 + (row.d : ℝ)) := by
  obtain ⟨hd0, hd5⟩ := s2_row_d_nonneg_and_lt_half hrow
  have hd1 : (row.d : ℝ) < 1 := by linarith
  obtain ⟨Cdiff, hCdiff0, hCdiff⟩ := s2_Q_sub_kernel_uniform hα hχ row hd1
  obtain ⟨Cf, hCf0, hCf⟩ := hdecay
  obtain ⟨CW, hCW0, hCW⟩ := s2_W_rho_integral_bound hrow
  let CY : ℝ := (3 : ℝ) ^ (3 - α) * SwarmM10.ballRpowIntegral α
  have hCY0 : 0 ≤ CY := by
    have h3 : 0 ≤ (3 : ℝ) ^ (3 - α) := Real.rpow_nonneg (by norm_num) _
    exact mul_nonneg h3 (SwarmM10.ballRpowIntegral_nonneg α)
  let C : ℝ := Cf * Cdiff * CY * CW
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  intro lval hlval t ht ξ
  have hN1 : 1 ≤ N := by omega
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hBpos : ∀ W : Pos, 0 < predictionRadius row N lval W :=
    fun W => s2_predictionRadius_pos row hN1 hlpos W
  have hBle1 : ∀ W : Pos, predictionRadius row N lval W ≤ 1 := by
    intro W
    have h1 := s2_predictionRadius_le_h_theta hrow hN1 hlpos hlh W
    calc predictionRadius row N lval W
        ≤ signH row N * predictionTheta row N lval := h1
      _ ≤ 1 * predictionTheta row N lval :=
          mul_le_mul_of_nonneg_right hh1 hθ0.le
      _ = predictionTheta row N lval := one_mul _
      _ ≤ 1 := hθ1
  have hv_cont : Continuous (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
    refine Continuous.rpow_const ?_ ?_
    · exact continuous_const.add ((continuous_norm).pow 2)
    · intro v; left; positivity
  have hv_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hx_int : Integrable (fun x : Pos =>
      (Metric.closedBall ξ.1 2).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) x)
      (volume : Measure Pos) :=
    s2_shifted_closedBall_rpow_integrable hα.lt_three ξ.1 2 (by norm_num)
  -- define g and its measurability
  let g : Phase → ℝ := fun z =>
    ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
  have hYmap_meas : Measurable (fun z : Phase => ξ.1 - z.1) :=
    measurable_const.sub measurable_fst
  have hWmap_meas : Measurable (fun z : Phase => ξ.2 - z.2) :=
    measurable_const.sub measurable_snd
  let Qpair : Pos × Pos → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hQpair_meas : Measurable Qpair := measurable_predictionQ hχ row N lval
  have hQz_meas : Measurable (fun z : Phase =>
      predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)) := by
    have hpair : Measurable (fun z : Phase => (ξ.1 - z.1, ξ.2 - z.2)) :=
      hYmap_meas.prodMk hWmap_meas
    have h1 : Measurable (fun z : Phase => Qpair (ξ.1 - z.1, ξ.2 - z.2)) :=
      hQpair_meas.comp hpair
    convert h1 using 1
  have hKz_meas : Measurable (fun z : Phase => rieszKernel α (ξ.1 - z.1)) :=
    (ProofsB.measurable_rieszKernel α).comp hYmap_meas
  have hg_meas : Measurable g := (hQz_meas.sub hKz_meas).norm
  have hf_meas : Measurable (law N t) := hmeasF N hN1 t ht
  have hfg_meas : AEStronglyMeasurable (fun z : Phase => law N t z * g z)
      (volume : Measure Phase) :=
    (hf_meas.mul hg_meas).aestronglyMeasurable
  -- wide pointwise bound on g
  have hg_wide : ∀ z : Phase, g z ≤ Cdiff *
      ((Metric.closedBall ξ.1 2).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) z.1) := by
    intro z
    have h1 := hCdiff hN1 hlpos hlh.le (ξ.1 - z.1) (ξ.2 - z.2)
    by_cases hc : ‖ξ.1 - z.1‖ ≤ 2 * predictionRadius row N lval (ξ.2 - z.2)
    · have h2 : ‖ξ.1 - z.1‖ ≤ 2 := by
        have := hBle1 (ξ.2 - z.2); linarith
      have hmem : z.1 ∈ Metric.closedBall ξ.1 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using h2
      have hxval : (Metric.closedBall ξ.1 2).indicator
          (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) z.1 = ‖ξ.1 - z.1‖ ^ (-α) := by
        rw [Set.indicator_of_mem hmem]
      rw [if_pos hc] at h1
      rw [hxval]
      simpa [g] using h1
    · rw [if_neg hc] at h1
      have hg0 : g z = 0 := le_antisymm (by simpa [g] using h1) (norm_nonneg _)
      rw [hg0]
      have hxnonneg : 0 ≤ (Metric.closedBall ξ.1 2).indicator
          (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) z.1 :=
        Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _
      exact mul_nonneg hCdiff0 hxnonneg
  -- majorant integrability and H integrability
  let hx : Pos → ℝ := fun x =>
    (Metric.closedBall ξ.1 2).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) x
  let hv : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
  have hx_int' : Integrable hx volume := hx_int
  have hprod_int : Integrable (fun p : Pos × Pos => hx p.1 * hv p.2)
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    hx_int'.mul_prod hv_int
  have hM_int : Integrable (fun z : Phase => Cf * Cdiff * (hx z.1 * hv z.2))
      (volume : Measure Phase) := by
    have h := hprod_int.const_mul (Cf * Cdiff)
    rw [Measure.volume_eq_prod Pos Pos]
    refine h.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.mul_apply]
  have hH_bound : ∀ z : Phase,
      ‖law N t z * g z‖ ≤ Cf * Cdiff * (hx z.1 * hv z.2) := by
    intro z
    have hf0 : ‖law N t z‖ ≤
        Cf * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg N hN1 t ht z)]
      exact hCf N hN1 t ht z.1 z.2
    have hxw : (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖z.1‖ ^ 2 := by nlinarith [sq_nonneg ‖z.1‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hvn : 0 ≤ hv z.2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z.2‖ ^ 2) _
    have hf_le_norm : law N t z = ‖law N t z‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg N hN1 t ht z)]
    have hf_le : law N t z ≤ Cf * hv z.2 := by
      rw [hf_le_norm]
      calc ‖law N t z‖
          ≤ Cf * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := hf0
        _ ≤ Cf * 1 * hv z.2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hxw hCf0) hvn
        _ = Cf * hv z.2 := by ring
    have hgn : 0 ≤ g z := norm_nonneg _
    have hxnn : 0 ≤ hx z.1 :=
      Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _
    calc ‖law N t z * g z‖ = law N t z * g z := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnonneg N hN1 t ht z) hgn)]
      _ ≤ (Cf * hv z.2) * (Cdiff * hx z.1) :=
          mul_le_mul hf_le (hg_wide z) hgn (mul_nonneg hCf0 hvn)
      _ = Cf * Cdiff * (hx z.1 * hv z.2) := by ring
  have hH_int : Integrable (fun z : Phase => law N t z * g z) (volume : Measure Phase) :=
    hM_int.mono' hfg_meas (Eventually.of_forall hH_bound)
  have hH_int_prod : Integrable (fun p : Pos × Pos => law N t p * g p)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [Measure.volume_eq_prod Pos Pos] at hH_int
    exact hH_int
  have hFubini : (∫ z : Phase, law N t z * g z ∂(volume : Measure Phase))
      = ∫ v : Pos, ∫ x : Pos, law N t (x, v) * g (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact MeasureTheory.integral_prod_symm (fun p : Pos × Pos => law N t p * g p) hH_int_prod
  -- inner bound for each velocity
  have hinner : ∀ v : Pos, (∫ x : Pos, law N t (x, v) * g (x, v) ∂volume)
      ≤ Cf * Cdiff * CY * (hv v * (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))) := by
    intro v
    let Bv : ℝ := predictionRadius row N lval (ξ.2 - v)
    have hBv0 : 0 < Bv := hBpos (ξ.2 - v)
    have hBv1 : Bv ≤ 1 := hBle1 (ξ.2 - v)
    let hxR : Pos → ℝ := fun x =>
      (Metric.closedBall ξ.1 (2 * Bv)).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) x
    have hpt : ∀ x : Pos, law N t (x, v) * g (x, v) ≤ Cf * Cdiff * hv v * hxR x := by
      intro x
      have hf0 : ‖law N t (x, v)‖ ≤
          Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg N hN1 t ht (x, v))]
        exact hCf N hN1 t ht x v
      have hxw : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      have hvn : 0 ≤ hv v := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2) _
      have hfx_nn : 0 ≤ law N t (x, v) := hnonneg N hN1 t ht (x, v)
      have hf_eq : law N t (x, v) = ‖law N t (x, v)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg N hN1 t ht (x, v))]
      have hf_le : law N t (x, v) ≤ Cf * hv v := by
        rw [hf_eq]
        calc ‖law N t (x, v)‖
            ≤ Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := hf0
          _ ≤ Cf * 1 * hv v := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxw hCf0) hvn
          _ = Cf * hv v := by ring
      have hg1 := hCdiff hN1 hlpos hlh.le (ξ.1 - x) (ξ.2 - v)
      have hg_nn : 0 ≤ g (x, v) := norm_nonneg _
      by_cases hc : ‖ξ.1 - x‖ ≤ 2 * Bv
      · have hmemR : x ∈ Metric.closedBall ξ.1 (2 * Bv) := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hc
        have hxRval : hxR x = ‖ξ.1 - x‖ ^ (-α) := by
          dsimp only [hxR]
          rw [Set.indicator_of_mem hmemR]
        rw [if_pos hc] at hg1
        have hg_le : g (x, v) ≤ Cdiff * ‖ξ.1 - x‖ ^ (-α) := by
          simpa [g] using hg1
        rw [hxRval]
        calc law N t (x, v) * g (x, v)
            ≤ (Cf * hv v) * (Cdiff * ‖ξ.1 - x‖ ^ (-α)) :=
              mul_le_mul hf_le hg_le hg_nn (mul_nonneg hCf0 hvn)
          _ = Cf * Cdiff * hv v * ‖ξ.1 - x‖ ^ (-α) := by ring
      · rw [if_neg hc] at hg1
        have hg0 : g (x, v) = 0 := le_antisymm (by simpa [g] using hg1) hg_nn
        have hxRn : 0 ≤ hxR x :=
          Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _
        rw [hg0, mul_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCf0 hCdiff0) hvn) hxRn
    have hxR_int : Integrable hxR volume := by
      have h := s2_shifted_closedBall_rpow_integrable hα.lt_three ξ.1 (2 * Bv) (by positivity)
      simpa [hxR] using h
    have hfv_meas : AEStronglyMeasurable (fun x : Pos => law N t (x, v) * g (x, v)) volume := by
      have hmeas := (hf_meas.mul hg_meas)
      have hpairid : Measurable (fun x : Pos => (x, v)) :=
        measurable_id.prodMk (measurable_const (a := v))
      have hcomp := hmeas.comp hpairid
      exact hcomp.aestronglyMeasurable
    have hfv_int : Integrable (fun x : Pos => law N t (x, v) * g (x, v)) volume := by
      refine (hxR_int.const_mul (Cf * Cdiff * hv v)).mono' hfv_meas ?_
      refine Eventually.of_forall fun x => ?_
      have h := hpt x
      have hnn : 0 ≤ law N t (x, v) * g (x, v) :=
        mul_nonneg (hnonneg N hN1 t ht (x, v)) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc law N t (x, v) * g (x, v) ≤ Cf * Cdiff * hv v * hxR x := h
        _ = (Cf * Cdiff * hv v) * hxR x := by ring
    have hmono_inner : (∫ x : Pos, law N t (x, v) * g (x, v) ∂volume)
        ≤ ∫ x : Pos, Cf * Cdiff * hv v * hxR x ∂volume :=
      integral_mono hfv_int (hxR_int.const_mul _) hpt
    have hrad : (∫ x : Pos, hxR x ∂volume)
        ≤ CY * Bv ^ (1 + (row.d : ℝ)) := by
      have hshift := s2_integral_closedBall_sub_rpow α (2 * Bv) ξ.1
      rw [hshift]
      have h := s2_closedBall_rpow_integral_le (α := α) (d := (row.d : ℝ)) (B := Bv)
        hα.pos hα.lt_three hd2 hBv0 hBv1
      simpa [CY] using h
    calc (∫ x : Pos, law N t (x, v) * g (x, v) ∂volume)
        ≤ ∫ x : Pos, Cf * Cdiff * hv v * hxR x ∂volume := hmono_inner
      _ = Cf * Cdiff * hv v * ∫ x : Pos, hxR x ∂volume := by
          rw [integral_const_mul]
      _ ≤ Cf * Cdiff * hv v * (CY * Bv ^ (1 + (row.d : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = Cf * Cdiff * CY * (hv v * Bv ^ (1 + (row.d : ℝ))) := by ring
  -- outer integration
  have hOuterL_int : Integrable (fun v : Pos => ∫ x : Pos, law N t (x, v) * g (x, v) ∂volume)
      volume := hH_int_prod.integral_prod_right
  have hRfun_cont : Continuous (fun v : Pos =>
      hv v * (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))) := by
    have hBcont : Continuous (fun W : Pos => predictionRadius row N lval W) :=
      (contDiff_predictionRadius row N lval hθ0).continuous
    have hBvcont : Continuous (fun v : Pos => predictionRadius row N lval (ξ.2 - v)) :=
      hBcont.comp (continuous_const.sub continuous_id)
    have hBpowcont : Continuous (fun v : Pos =>
        (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))) := by
      refine Continuous.rpow_const hBvcont ?_
      intro v; left; exact (hBpos (ξ.2 - v)).ne'
    exact hv_cont.mul hBpowcont
  have hOuterR_int : Integrable (fun v : Pos =>
      Cf * Cdiff * CY * (hv v * (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))))
      volume := by
    refine (hv_int.const_mul (Cf * Cdiff * CY)).mono'
      (continuous_const.mul hRfun_cont).aestronglyMeasurable ?_
    refine Eventually.of_forall fun v => ?_
    have hvn : 0 ≤ hv v := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2) _
    have hBpow1 : (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)) ≤ 1 := by
      have he : 0 ≤ 1 + (row.d : ℝ) := by linarith
      exact Real.rpow_le_one (hBpos (ξ.2 - v)).le (hBle1 (ξ.2 - v)) he
    have hnn : 0 ≤ Cf * Cdiff * CY * (hv v *
        (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))) := by
      have h1 : 0 ≤ hv v * (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)) :=
        mul_nonneg hvn (Real.rpow_nonneg (hBpos _).le _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hCf0 hCdiff0) hCY0) h1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hmul : hv v * (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)) ≤ hv v := by
      simpa using mul_le_mul_of_nonneg_left hBpow1 hvn
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have houter_mono : (∫ v : Pos, ∫ x : Pos, law N t (x, v) * g (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos))
      ≤ ∫ v : Pos, Cf * Cdiff * CY * (hv v *
          (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)))
            ∂(volume : Measure Pos) :=
    integral_mono hOuterL_int hOuterR_int hinner
  have houter_eq : (∫ v : Pos, Cf * Cdiff * CY * (hv v *
        (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)))
          ∂(volume : Measure Pos))
      = Cf * Cdiff * CY * (∫ W : Pos, (1 + ‖ξ.2 - W‖ ^ 2) ^ (-2 : ℝ) *
          (predictionRadius row N lval W) ^ (1 + (row.d : ℝ)) ∂(volume : Measure Pos)) := by
    let G : Pos → ℝ := fun W =>
      (1 + ‖ξ.2 - W‖ ^ 2) ^ (-2 : ℝ) * (predictionRadius row N lval W) ^ (1 + (row.d : ℝ))
    have hshift : (∫ v : Pos, hv v * (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))
        ∂volume) = ∫ W : Pos, G W ∂volume := by
      have h := MeasureTheory.integral_sub_left_eq_self G volume ξ.2
      have hfun : (fun v : Pos => hv v *
          (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))) = fun v => G (ξ.2 - v) := by
        funext v
        dsimp only [G, hv]
        have hsub : ξ.2 - (ξ.2 - v) = v := by abel
        rw [hsub]
      rw [hfun]
      exact h
    have hfun2 : (fun v : Pos => Cf * Cdiff * CY * (hv v *
        (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)))) =
        fun v => (Cf * Cdiff * CY) * (hv v *
          (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ))) := by
      funext v; ring
    rw [hfun2, integral_const_mul, hshift]
  have hW := hCW hN hlval ξ.2
  calc (∫ z : Phase, law N t z * g z ∂(volume : Measure Phase))
      = ∫ v : Pos, ∫ x : Pos, law N t (x, v) * g (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := hFubini
    _ ≤ ∫ v : Pos, Cf * Cdiff * CY * (hv v *
          (predictionRadius row N lval (ξ.2 - v)) ^ (1 + (row.d : ℝ)))
            ∂(volume : Measure Pos) := houter_mono
    _ = Cf * Cdiff * CY * (∫ W : Pos, (1 + ‖ξ.2 - W‖ ^ 2) ^ (-2 : ℝ) *
          (predictionRadius row N lval W) ^ (1 + (row.d : ℝ)) ∂(volume : Measure Pos)) :=
        houter_eq
    _ ≤ Cf * Cdiff * CY * (CW * lval ^ (1 + (row.d : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hW (by positivity)
    _ = C * lval ^ (1 + (row.d : ℝ)) := by
        dsimp [C]; ring

end RieszChaos.ProofsB
