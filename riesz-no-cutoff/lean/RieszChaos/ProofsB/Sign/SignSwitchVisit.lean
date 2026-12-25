module

public import RieszChaos.ProofsB.Sign.SignSwitchMeasure

/-!
# The visit-volume bound and the uniform velocity-weight integral
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

lemma velocity_weight_integral_le {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ N : ℕ, 1 ≤ N → ∀ vi : Pos,
      Integrable (fun vk : Pos => (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
          (1 + ‖vi - vk‖) *
          (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)) volume ∧
      (∫ vk : Pos, (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
          (1 + ‖vi - vk‖) *
          (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row) ∂volume)
        ≤ Cv * (1 + ‖vi‖) := by
  have hp0 : 0 < predictionP row := predictionP_pos hrow
  have hp3 : 2 * predictionP row < 3 := predictionP_two_mul_lt_three hrow
  let p := predictionP row
  let C0 := (1 / 2 : ℝ) ^ (-p)
  have hC0pos : 0 < C0 := Real.rpow_pos_of_pos (by norm_num) _
  have hC0nonneg : 0 ≤ C0 := hC0pos.le
  let G : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
  have hGint : Integrable G volume :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  have hGnn : ∀ v, 0 ≤ G v := fun v => Real.rpow_nonneg (by positivity) _
  have hGle : ∀ v, G v ≤ 1 := by
    intro v
    have h1 : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hG1int : Integrable (fun v : Pos => (1 + ‖v‖) * G v) volume := by
    have hmaj : Integrable (fun v : Pos => 2 * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) volume :=
      (RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 3) (by norm_num)).const_mul 2
    have hmeas : AEStronglyMeasurable (fun v : Pos => (1 + ‖v‖) * G v) volume := by
      have hc : Continuous (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const
          (fun v => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)))
      exact ((continuous_const.add continuous_norm).mul hc).aestronglyMeasurable
    refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ (1 + ‖v‖) * G v := mul_nonneg (by positivity) (hGnn v)
    rw [abs_of_nonneg hnn]
    have hle : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hmul : (1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) =
        (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by
      calc (1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
          = (1 + ‖v‖ ^ 2) ^ (1 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
              rw [Real.rpow_one]
        _ = (1 + ‖v‖ ^ 2) ^ (1 + (-4)) := (Real.rpow_add hpos 1 (-4)).symm
        _ = (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by norm_num
    calc (1 + ‖v‖) * G v ≤ (2 * (1 + ‖v‖ ^ 2)) * G v :=
          mul_le_mul_of_nonneg_right hle (hGnn v)
      _ = 2 * ((1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) := by dsimp [G]; ring
      _ = 2 * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by rw [hmul]
  let IG1 : ℝ := ∫ v : Pos, (1 + ‖v‖) * G v ∂volume
  have hIG10 : 0 ≤ IG1 :=
    integral_nonneg (fun v => mul_nonneg (by positivity) (hGnn v))
  let IB : ℝ := ∫ x in Metric.closedBall (0 : Pos) 1, ‖x‖ ^ (-2 * p) ∂volume
  have hIBint : IntegrableOn (fun x : Pos => ‖x‖ ^ (-2 * p))
      (Metric.closedBall (0 : Pos) 1) volume := by
    have h := integrableOn_closedBall_norm_rpow (p := p) (by simpa [p] using hp3)
    simpa [p] using h
  have hIB0 : 0 ≤ IB :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  let Cv : ℝ := 20 * C0 + 2 * C0 * IB + C0 * IG1
  have hCv0 : 0 ≤ Cv := by
    have h1 : 0 ≤ 20 * C0 := by positivity
    have h2 : 0 ≤ 2 * C0 * IB := by positivity
    have h3 : 0 ≤ C0 * IG1 := by positivity
    dsimp [Cv]; linarith
  refine ⟨Cv, hCv0, ?_⟩
  intro N hN vi
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) := predictionTheta_pos row hN hbpos
  have hθ1 : predictionTheta row N (signB row N) ≤ 1 := predictionTheta_le_one hrow hN
  let θ := predictionTheta row N (signB row N)
  have hρpos : ∀ W : Pos, 0 < predictionRho row N (signB row N) W :=
    fun W => predictionRho_pos row N (signB row N) W hθpos
  let f : Pos → ℝ := fun vk =>
    G vk * ((1 + ‖vi - vk‖) *
      (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p))
  have hfnn : ∀ vk, 0 ≤ f vk := by
    intro vk
    dsimp [f]
    exact mul_nonneg (hGnn vk)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hρpos _).le _))
  have hf_meas : AEStronglyMeasurable f volume := by
    have hGcont : Continuous G := by
      dsimp [G]
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun v => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2)))
    have hρcont : Continuous (fun vk : Pos =>
        predictionRho row N (signB row N) (vi - vk)) :=
      ((contDiff_predictionRho row N (signB row N) hθpos).continuous).comp
        ((continuous_const : Continuous fun _ : Pos => vi).sub continuous_id)
    have h1cont : Continuous (fun vk : Pos => 1 + ‖vi - vk‖) :=
      (continuous_const : Continuous fun _ : Pos => (1 : ℝ)).add
        (continuous_norm.comp ((continuous_const : Continuous fun _ : Pos => vi).sub continuous_id))
    have hpowcont : Continuous (fun vk : Pos =>
        (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p)) :=
      hρcont.rpow_const (fun vk => Or.inl (hρpos (vi - vk)).ne')
    exact (hGcont.mul (h1cont.mul hpowcont)).aestronglyMeasurable
  have hBnd_int : Integrable (fun vk : Pos =>
      G vk * (2 * C0 * θ ^ (-2 * p) + C0 * (1 + ‖vi‖) * (1 + ‖vk‖))) volume := by
    have h1 : Integrable (fun vk : Pos => (2 * C0 * θ ^ (-2 * p)) * G vk) volume :=
      hGint.const_mul _
    have h2 : Integrable (fun vk : Pos => (C0 * (1 + ‖vi‖)) * ((1 + ‖vk‖) * G vk)) volume :=
      hG1int.const_mul _
    have hsum := h1.add h2
    convert hsum using 1
    funext vk
    simp only [Pi.add_apply]
    ring
  have hfint : Integrable f volume := by
    refine hBnd_int.mono' hf_meas (Filter.Eventually.of_forall fun vk => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn vk)]
    dsimp [f]
    calc G vk * ((1 + ‖vi - vk‖) *
          (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p))
        ≤ G vk * (2 * C0 * θ ^ (-2 * p) + C0 * (1 + ‖vi‖) * (1 + ‖vk‖)) := by
          apply mul_le_mul_of_nonneg_left _ (hGnn vk)
          have hw := switch_weight_pointwise_global hrow hN vi vk
          simpa [θ, p, C0, mul_assoc] using hw
      _ = G vk * (2 * C0 * θ ^ (-2 * p) + C0 * (1 + ‖vi‖) * (1 + ‖vk‖)) := rfl
  have hAmeas : MeasurableSet (Metric.closedBall vi θ) :=
    (Metric.isClosed_closedBall).measurableSet
  have hDmeas : MeasurableSet (Metric.closedBall vi 1) :=
    (Metric.isClosed_closedBall).measurableSet
  let A := Metric.closedBall vi θ
  let D := Metric.closedBall vi 1
  let B := D \ A
  let C := Dᶜ
  have hA_sub_D : A ⊆ D := Metric.closedBall_subset_closedBall hθ1
  have hDfin : volume D < ⊤ := measure_closedBall_lt_top
  -- Region A
  have hA_int : ∫ vk in A, f vk ∂volume ≤ 20 * C0 := by
    have hpt : ∀ vk ∈ A, ‖f vk‖ ≤ 2 * C0 * θ ^ (-2 * p) := by
      intro vk hvk
      have hUθ : ‖vi - vk‖ ≤ θ := by
        simpa [A, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hvk
      rw [Real.norm_eq_abs, abs_of_nonneg (hfnn vk)]
      dsimp [f]
      calc G vk * ((1 + ‖vi - vk‖) *
            (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p))
          ≤ 1 * ((1 + ‖vi - vk‖) *
              (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p)) :=
            mul_le_mul_of_nonneg_right (hGle vk) (by
              apply mul_nonneg (by positivity)
              exact Real.rpow_nonneg (hρpos _).le _)
        _ = (1 + ‖vi - vk‖) *
              (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p) := one_mul _
        _ ≤ 2 * C0 * θ ^ (-2 * p) := by
            have hw := switch_weight_le_A hrow hN (W := vi - vk) (by simpa [θ] using hUθ)
            simpa [θ, p, C0, mul_assoc] using hw
    have hfinA : volume A < ⊤ := by
      simpa [A] using measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := vi) (r := θ)
    have habs := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) (s := A)
      (C := 2 * C0 * θ ^ (-2 * p)) hfinA hpt
    have hnonneg : 0 ≤ ∫ vk in A, f vk ∂volume :=
      integral_nonneg (fun vk => hfnn vk)
    have hle : ∫ vk in A, f vk ∂volume ≤ 2 * C0 * θ ^ (-2 * p) * volume.real A := by
      simpa [abs_of_nonneg hnonneg] using habs
    have hvolA : volume.real A ≤ 10 * θ ^ 3 := by
      simpa [A] using closedBall_volume_real_le vi hθpos.le
    calc ∫ vk in A, f vk ∂volume
        ≤ 2 * C0 * θ ^ (-2 * p) * volume.real A := hle
      _ ≤ 2 * C0 * θ ^ (-2 * p) * (10 * θ ^ 3) := by
          apply mul_le_mul_of_nonneg_left hvolA (by positivity)
      _ = 20 * C0 * (θ ^ (-2 * p) * θ ^ 3) := by ring
      _ = 20 * C0 * θ ^ (3 - 2 * p) := by
          congr 1
          rw [← Real.rpow_natCast θ 3, ← Real.rpow_add hθpos]
          congr 1
          ring
      _ ≤ 20 * C0 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_one hθpos.le hθ1 (by linarith [hp3])
      _ = 20 * C0 := by ring
  -- Change of variables for the norm power on D
  let e := subLeftEquiv vi
  have hmp := measurePreserving_subLeftEquiv vi
  have hpre : e ⁻¹' Metric.closedBall (0 : Pos) 1 = D := by
    ext x
    simp [e, subLeftEquiv_apply, D, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hfun : (fun y : Pos => ‖y‖ ^ (-2 * p)) ∘ e =
      fun x : Pos => ‖vi - x‖ ^ (-2 * p) := by
    funext x
    simp [e, subLeftEquiv_apply]
  have hUintBall : IntegrableOn (fun x : Pos => ‖vi - x‖ ^ (-2 * p)) D volume := by
    have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun y : Pos => ‖y‖ ^ (-2 * p)) (s := Metric.closedBall (0 : Pos) 1)).mpr hIBint
    rwa [hpre, hfun] at h
  have hIB_eq : ∫ x in D, ‖vi - x‖ ^ (-2 * p) ∂volume = IB := by
    have hset := MeasureTheory.setIntegral_map_equiv (μ := (volume : Measure Pos)) e
      (fun y : Pos => ‖y‖ ^ (-2 * p)) (Metric.closedBall (0 : Pos) 1)
    rw [hmp.map_eq] at hset
    rw [hpre] at hset
    simp [e, subLeftEquiv_apply] at hset
    simpa [IB] using hset.symm
  -- Region B
  have hB_int : ∫ vk in B, f vk ∂volume ≤ 2 * C0 * IB := by
    have hBmeas : MeasurableSet B := hDmeas.diff hAmeas
    have hB_sub_D : B ⊆ D := Set.diff_subset
    have hg_intD : IntegrableOn (fun vk : Pos => 2 * C0 * ‖vi - vk‖ ^ (-2 * p)) D volume :=
      hUintBall.const_mul _
    have hg_intB : IntegrableOn (fun vk : Pos => 2 * C0 * ‖vi - vk‖ ^ (-2 * p)) B volume :=
      hg_intD.mono_set hB_sub_D
    have hfB : IntegrableOn f B volume := hfint.integrableOn
    have hmono : ∫ vk in B, f vk ∂volume
        ≤ ∫ vk in B, 2 * C0 * ‖vi - vk‖ ^ (-2 * p) ∂volume := by
      apply setIntegral_mono_on hfB hg_intB hBmeas
      intro vk hvk
      obtain ⟨hvkD, hvkA⟩ := hvk
      have hU1 : ‖vi - vk‖ ≤ 1 := by
        simpa [D, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hvkD
      have hθU : θ ≤ ‖vi - vk‖ := by
        have hnot : ¬ (‖vi - vk‖ ≤ θ) := by
          intro hle
          apply hvkA
          simpa [A, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle
        linarith
      have hw := switch_weight_le_B hrow hN (W := vi - vk) (by simpa [θ] using hθU) hU1
      dsimp [f]
      calc G vk * ((1 + ‖vi - vk‖) *
            (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p))
          ≤ 1 * ((1 + ‖vi - vk‖) *
              (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p)) :=
            mul_le_mul_of_nonneg_right (hGle vk) (by
              apply mul_nonneg (by positivity)
              exact Real.rpow_nonneg (hρpos _).le _)
        _ = (1 + ‖vi - vk‖) *
              (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p) := one_mul _
        _ ≤ 2 * C0 * ‖vi - vk‖ ^ (-2 * p) := by
            simpa [θ, p, C0, mul_assoc] using hw
    have hle_D : ∫ vk in B, 2 * C0 * ‖vi - vk‖ ^ (-2 * p) ∂volume
        ≤ ∫ vk in D, 2 * C0 * ‖vi - vk‖ ^ (-2 * p) ∂volume := by
      apply setIntegral_mono_set hg_intD
      · exact Filter.Eventually.of_forall (fun x => by
          apply mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
      · exact Filter.Eventually.of_forall (fun x hx => hB_sub_D hx)
    have hDint : ∫ vk in D, 2 * C0 * ‖vi - vk‖ ^ (-2 * p) ∂volume = 2 * C0 * IB := by
      rw [integral_const_mul, hIB_eq]
    calc ∫ vk in B, f vk ∂volume
        ≤ ∫ vk in B, 2 * C0 * ‖vi - vk‖ ^ (-2 * p) ∂volume := hmono
      _ ≤ ∫ vk in D, 2 * C0 * ‖vi - vk‖ ^ (-2 * p) ∂volume := hle_D
      _ = 2 * C0 * IB := hDint
  -- Region C
  have hC_int : ∫ vk in C, f vk ∂volume ≤ C0 * (1 + ‖vi‖) * IG1 := by
    have hCmeas : MeasurableSet C := hDmeas.compl
    let gC : Pos → ℝ := fun vk => (C0 * (1 + ‖vi‖)) * ((1 + ‖vk‖) * G vk)
    have hgC_int : Integrable gC volume := hG1int.const_mul _
    have hgC_nn : ∀ vk, 0 ≤ gC vk := by
      intro vk
      dsimp [gC]
      exact mul_nonneg (mul_nonneg hC0nonneg (by positivity))
        (mul_nonneg (by positivity) (hGnn vk))
    have hmono : ∫ vk in C, f vk ∂volume ≤ ∫ vk in C, gC vk ∂volume := by
      apply setIntegral_mono_on hfint.integrableOn hgC_int.integrableOn hCmeas
      intro vk hvk
      have hUge : 1 ≤ ‖vi - vk‖ := by
        have hnot : ¬ (‖vi - vk‖ ≤ 1) := by
          intro hle
          apply hvk
          simpa [D, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle
        linarith
      have hw := switch_weight_le_C hrow hN vi vk hUge
      dsimp [f, gC]
      calc G vk * ((1 + ‖vi - vk‖) *
            (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p))
          ≤ G vk * ((1 / 2 : ℝ) ^ (-p) * (1 + ‖vi‖) * (1 + ‖vk‖)) :=
            mul_le_mul_of_nonneg_left (by simpa [p] using hw) (hGnn vk)
        _ = (C0 * (1 + ‖vi‖)) * ((1 + ‖vk‖) * G vk) := by
            dsimp [C0]; ring
    have hle_all : ∫ vk in C, gC vk ∂volume ≤ ∫ vk, gC vk ∂volume := by
      apply setIntegral_le_integral hgC_int (Filter.Eventually.of_forall hgC_nn)
    have hall : ∫ vk : Pos, gC vk ∂volume = C0 * (1 + ‖vi‖) * IG1 := by
      dsimp [gC]
      rw [integral_const_mul]
    calc ∫ vk in C, f vk ∂volume
        ≤ ∫ vk in C, gC vk ∂volume := hmono
      _ ≤ ∫ vk, gC vk ∂volume := hle_all
      _ = C0 * (1 + ‖vi‖) * IG1 := hall
  -- split the integral
  have hsplit1 := integral_add_compl (μ := volume) hAmeas hfint
  have hcompl_eq : Aᶜ = B ∪ C := by
    ext x
    constructor
    · intro hx
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxD, hx⟩
      · exact Or.inr hxD
    · rintro (⟨hxD, hxA⟩ | hxD)
      · intro hxA'; exact hxA hxA'
      · intro hxA'; exact hxD (hA_sub_D hxA')
  have hAB_disj : Disjoint B C := by
    rw [Set.disjoint_left]
    intro x hxB hxC
    exact hxC hxB.1
  have hBmeas : MeasurableSet B := hDmeas.diff hAmeas
  have hCmeas : MeasurableSet C := hDmeas.compl
  have hsplit2 : ∫ vk in B, f vk ∂volume + ∫ vk in C, f vk ∂volume
      = ∫ vk in Aᶜ, f vk ∂volume := by
    rw [hcompl_eq]
    exact (setIntegral_union (μ := volume) hAB_disj hCmeas
      hfint.integrableOn hfint.integrableOn).symm
  have htotal : ∫ vk : Pos, f vk ∂volume
      = ∫ vk in A, f vk ∂volume +
        (∫ vk in B, f vk ∂volume + ∫ vk in C, f vk ∂volume) := by
    calc ∫ vk : Pos, f vk ∂volume
        = ∫ vk in A, f vk ∂volume + ∫ vk in Aᶜ, f vk ∂volume := hsplit1.symm
      _ = ∫ vk in A, f vk ∂volume +
            (∫ vk in B, f vk ∂volume + ∫ vk in C, f vk ∂volume) := by rw [← hsplit2]
  have hfeq : (fun vk : Pos => (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
        (1 + ‖vi - vk‖) *
        (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)) = f := by
    funext vk
    dsimp [f, G, p]
    ring
  have hC_int' : ∫ vk in C, f vk ∂volume ≤ C0 * IG1 * (1 + ‖vi‖) := by
    have : C0 * (1 + ‖vi‖) * IG1 = C0 * IG1 * (1 + ‖vi‖) := by ring
    rw [← this]
    exact hC_int
  have hsum_bound : ∫ vk in A, f vk ∂volume +
      (∫ vk in B, f vk ∂volume + ∫ vk in C, f vk ∂volume)
      ≤ 20 * C0 + (2 * C0 * IB + C0 * IG1 * (1 + ‖vi‖)) := by
    linarith [hA_int, hB_int, hC_int']
  have hvi0 : 0 ≤ ‖vi‖ := norm_nonneg vi
  have hfinal : 20 * C0 + (2 * C0 * IB + C0 * IG1 * (1 + ‖vi‖))
      ≤ Cv * (1 + ‖vi‖) := by
    have h1vi : 1 ≤ 1 + ‖vi‖ := by linarith
    have hAB0 : 0 ≤ 20 * C0 + 2 * C0 * IB := by
      have h1 : 0 ≤ 20 * C0 := by positivity
      have h2 : 0 ≤ 2 * C0 * IB := by positivity
      linarith
    have hC0IG : 0 ≤ C0 * IG1 := mul_nonneg hC0nonneg hIG10
    have := mul_le_mul_of_nonneg_left h1vi hAB0
    have hCpart : C0 * IG1 * (1 + ‖vi‖) = C0 * IG1 * (1 + ‖vi‖) := rfl
    dsimp [Cv]
    nlinarith [this, mul_nonneg hC0IG hvi0]
  have hmain : ∫ vk : Pos, f vk ∂volume ≤ Cv * (1 + ‖vi‖) := by
    calc ∫ vk : Pos, f vk ∂volume
        = ∫ vk in A, f vk ∂volume +
            (∫ vk in B, f vk ∂volume + ∫ vk in C, f vk ∂volume) := htotal
      _ ≤ 20 * C0 + (2 * C0 * IB + C0 * IG1 * (1 + ‖vi‖)) := hsum_bound
      _ ≤ Cv * (1 + ‖vi‖) := hfinal
  refine ⟨?_, ?_⟩
  · rw [hfeq]; exact hfint
  · rw [hfeq]; exact hmain

theorem switchS_volume_integral_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ zi : Phase,
        Integrable (fun zk : Phase => f s zk * switchS row N zi zk) volume ∧
        (∫ zk : Phase, f s zk * switchS row N zi zk ∂volume) ≤
          C * (1 + ‖velocity zi‖) * signM row N := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_phase_density_decay hf
  obtain ⟨Cv, hCv0, hCv⟩ := velocity_weight_integral_le hrow
  let C : ℝ := 5400 * Cf * Cv
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro N hN s hs zi
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  have hθpos : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN (signB_pos row hN)
  have hmpos : 0 < signm row N := signm_pos row hN
  have hSmeas_pair : Measurable (fun p : Phase × Phase => switchS row N p.1 p.2) :=
    measurable_switchS row hN
  have hSmeas_zk : Measurable (fun zk : Phase => switchS row N zi zk) := by
    let G : Phase × Phase → ℝ := fun p => switchS row N p.1 p.2
    have hG : Measurable G := hSmeas_pair
    have hslice : Measurable (fun zk : Phase => G (zi, zk)) := by
      exact hG.comp (measurable_const.prodMk measurable_id)
    have heq : (fun zk : Phase => switchS row N zi zk) = fun zk : Phase => G (zi, zk) := by
      funext zk; rfl
    rwa [heq]
  have hfint_s : Integrable (f s) volume :=
    (hf.toBaseProfile.classical).integrable s hsprof
  have hfint_abs : Integrable (fun z : Phase => |f s z|) volume := by
    simpa [Real.norm_eq_abs] using hfint_s.norm
  have hf_meas_s : Measurable (fun z : Phase => f s z) :=
    (hf.toBaseProfile.toC2.contDiff_two s hsprof).continuous.measurable
  have hint_meas : AEStronglyMeasurable
      (fun zk : Phase => f s zk * switchS row N zi zk) volume :=
    (hf_meas_s.mul hSmeas_zk).aestronglyMeasurable
  have hS_abs_le : ∀ zk : Phase, |switchS row N zi zk| ≤ 1 := by
    intro zk
    unfold switchS
    split_ifs <;> norm_num
  have hint : Integrable (fun zk : Phase => f s zk * switchS row N zi zk) volume := by
    refine hfint_abs.mono' hint_meas (Filter.Eventually.of_forall fun zk => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul_of_nonneg_left (hS_abs_le zk) (abs_nonneg (f s zk))
    linarith [this, mul_one (|f s zk|)]
  refine ⟨hint, ?_⟩
  let vi : Pos := velocity zi
  let xi : Pos := position zi
  let F : Phase → ℝ := fun zk => f s zk * switchS row N zi zk
  have hint_prod : Integrable F (volume.prod volume) := hint
  have hiter : ∫ zk : Phase, F zk ∂volume
      = ∫ vk : Pos, ∫ xk : Pos, F (xk, vk) ∂volume ∂volume := by
    have hvol : (volume : Measure Phase) = (volume : Measure Pos).prod volume :=
      MeasureTheory.Measure.volume_eq_prod Pos Pos
    rw [hvol]
    exact integral_prod_symm F hint_prod
  let G : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
  have hGnn : ∀ v : Pos, 0 ≤ G v := fun v => Real.rpow_nonneg (by positivity) _
  -- integrand bound for a fixed velocity slice
  have hslice_bound : ∀ vk : Pos,
      ∫ xk : Pos, F (xk, vk) ∂volume
        ≤ 5400 * Cf * signM row N * G vk *
            ((1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^
                (-2 * predictionP row)) := by
    intro vk
    let E : Set Pos := {xk : Pos | switchS row N zi (xk, vk) = 1}
    have hEmeas : Measurable (fun xk : Pos => switchS row N zi (xk, vk)) := by
      let G : Phase × Phase → ℝ := fun p => switchS row N p.1 p.2
      have hG : Measurable G := hSmeas_pair
      have hmap : Measurable (fun xk : Pos => (zi, (xk, vk)) : Pos → Phase × Phase) := by
        refine Measurable.prodMk measurable_const ?_
        exact Measurable.prodMk measurable_id measurable_const
      have hslice : Measurable (fun xk : Pos => G (zi, (xk, vk))) := hG.comp hmap
      have heq : (fun xk : Pos => switchS row N zi (xk, vk)) =
          fun xk : Pos => G (zi, (xk, vk)) := by
        funext xk; rfl
      rwa [heq]
    have hEmeasSet : MeasurableSet E := hEmeas (measurableSet_singleton (1 : ℝ))
    let W : Pos := velocity zi - vk
    let B : ℝ := predictionRadius row N (signB row N) W
    let m : ℝ := signm row N
    have hBpos : 0 < B := predictionRadius_pos row hN (signB_pos row hN) W
    have hEfin : volume E < ⊤ := by
      have hsubball : E ⊆ Metric.closedBall xi (3 * B + 3 * m * ‖W‖) := by
        intro xk hxk
        have hS1 : switchS row N zi (xk, vk) = 1 := hxk
        unfold switchS at hS1
        have hcond : switchMinimum row N (position zi - position (xk, vk))
            (velocity zi - velocity (xk, vk)) ≤ 8 := by
          by_cases hle : switchMinimum row N (position zi - position (xk, vk))
              (velocity zi - velocity (xk, vk)) ≤ 8
          · exact hle
          · rw [if_neg hle] at hS1
            norm_num at hS1
        have hcond' : switchMinimum row N (xi - xk) W ≤ 8 := by
          simpa [xi, W, position, velocity] using hcond
        have hgeom := switchMinimum_le_eight_geometry hN hcond'
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hnorm : ‖xk - xi‖ ≤ 3 * B + 3 * m * ‖W‖ := by
          have h1 : ‖xi - xk‖ ≤ 3 * B + |switchMinimizer row N (xi - xk) W| * ‖W‖ := by
            have hsplit : xi - xk = ((xi - xk) + switchMinimizer row N (xi - xk) W • W) -
                switchMinimizer row N (xi - xk) W • W := by abel
            calc ‖xi - xk‖ = ‖((xi - xk) + switchMinimizer row N (xi - xk) W • W) -
                  switchMinimizer row N (xi - xk) W • W‖ := congrArg norm hsplit
              _ ≤ ‖(xi - xk) + switchMinimizer row N (xi - xk) W • W‖ +
                    ‖switchMinimizer row N (xi - xk) W • W‖ := norm_sub_le _ _
              _ ≤ 3 * B + |switchMinimizer row N (xi - xk) W| * ‖W‖ := by
                  have h2 : ‖switchMinimizer row N (xi - xk) W • W‖ =
                      |switchMinimizer row N (xi - xk) W| * ‖W‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                  rw [h2]
                  linarith [hgeom.2]
          have hτabs : |switchMinimizer row N (xi - xk) W| ≤ 3 * m := by
            have h1 := hgeom.1
            have h2 : (3 : ℝ) * signm row N = 3 * m := rfl
            linarith
          have hthis := mul_le_mul_of_nonneg_right hτabs (norm_nonneg W)
          have hrev : ‖xk - xi‖ = ‖xi - xk‖ := norm_sub_rev xk xi
          linarith
        exact hnorm
      exact lt_of_le_of_lt (measure_mono hsubball)
        (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := xi)
          (r := 3 * B + 3 * m * ‖W‖))
    have hF_nonneg : ∀ xk : Pos, 0 ≤ F (xk, vk) := by
      intro xk
      dsimp [F]
      exact mul_nonneg (hf.toBaseProfile.positive s hsprof (xk, vk)).le (by
        unfold switchS; split_ifs <;> norm_num)
    have hSzero : ∀ xk : Pos, xk ∉ E → switchS row N zi (xk, vk) = 0 := by
      intro xk hxk
      unfold switchS
      by_cases hc : switchMinimum row N (position zi - position (xk, vk))
          (velocity zi - velocity (xk, vk)) ≤ 8
      · exfalso
        apply hxk
        dsimp [E]
        unfold switchS
        rw [if_pos hc]
      · rw [if_neg hc]
    have hF_zero : ∀ xk : Pos, xk ∉ E → F (xk, vk) = 0 := by
      intro xk hxk
      dsimp [F]
      rw [hSzero xk hxk, mul_zero]
    have hIntE : ∫ xk : Pos, F (xk, vk) ∂volume = ∫ xk in E, F (xk, vk) ∂volume := by
      rw [← integral_indicator hEmeasSet]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun xk => by
        by_cases h : xk ∈ E
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h, hF_zero xk h]
    have hFintE_nonneg : 0 ≤ ∫ xk in E, F (xk, vk) ∂volume :=
      integral_nonneg (fun xk => hF_nonneg xk)
    have hpoint : ∀ xk ∈ E, ‖F (xk, vk)‖ ≤ Cf * G vk := by
      intro xk hxk
      have hS1 : switchS row N zi (xk, vk) = 1 := hxk
      have hfval_pos : 0 < f s (xk, vk) := hf.toBaseProfile.positive s hsprof _
      have hdec := hCf s hsprof (xk, vk)
      have hfle : f s (xk, vk) ≤ Cf * G vk := by
        rw [abs_of_pos hfval_pos] at hdec
        simpa [G] using hdec
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg xk)]
      dsimp [F]
      rw [hS1, mul_one]
      exact hfle
    have hboundE := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun xk : Pos => F (xk, vk)) (s := E) (C := Cf * G vk) hEfin hpoint
    have hslice : ∫ xk : Pos, F (xk, vk) ∂volume ≤ Cf * G vk * volume.real E := by
      rw [hIntE]
      have habs : ‖∫ xk in E, F (xk, vk) ∂volume‖ =
          ∫ xk in E, F (xk, vk) ∂volume := by
        rw [Real.norm_eq_abs, abs_of_nonneg hFintE_nonneg]
      rwa [habs] at hboundE
    have hslice_meas := switchS_slice_measure_le hrow hN zi vk
    have hEreal : volume.real E =
        volume.real {xk : Pos | switchS row N zi (xk, vk) = 1} := rfl
    have hGnonneg : 0 ≤ G vk := hGnn vk
    calc ∫ xk : Pos, F (xk, vk) ∂volume
        ≤ Cf * G vk * volume.real E := hslice
      _ ≤ Cf * G vk * (5400 * signM row N *
            (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) *
            (1 + ‖velocity zi - vk‖)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCf0 hGnonneg)
          simpa [E, W] using hslice_meas
      _ = 5400 * Cf * signM row N * G vk *
            ((1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^
                (-2 * predictionP row)) := by ring
  have hmpos2 : 0 < signm row N := hmpos
  have hsignM0 : 0 ≤ signM row N := by
    unfold signM
    exact mul_nonneg hmpos2.le (sq_nonneg _)
  have hconst_nonneg : 0 ≤ 5400 * Cf * signM row N := by positivity
  have hInner_int : Integrable (fun vk : Pos => ∫ xk : Pos, F (xk, vk) ∂volume) volume :=
    hint_prod.integral_prod_right
  have hCvpair := hCv N hN (velocity zi)
  have hCvint : Integrable (fun vk : Pos => (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
      (1 + ‖velocity zi - vk‖) *
      (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) volume :=
    hCvpair.1
  have hCvbound := hCvpair.2
  have hMajor_int : Integrable (fun vk : Pos => 5400 * Cf * signM row N * G vk *
        ((1 + ‖velocity zi - vk‖) *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row))) volume := by
    have h := hCvint.const_mul (5400 * Cf * signM row N)
    convert h using 1
    funext vk
    dsimp [G]
    ring
  have houter : ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
      ≤ ∫ vk : Pos, 5400 * Cf * signM row N * G vk *
          ((1 + ‖velocity zi - vk‖) *
            (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) ∂volume := by
    apply integral_mono hInner_int hMajor_int
    intro vk
    exact hslice_bound vk
  have hmaj_eq : ∫ vk : Pos, 5400 * Cf * signM row N * G vk *
        ((1 + ‖velocity zi - vk‖) *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) ∂volume
      = 5400 * Cf * signM row N *
        ∫ vk : Pos, (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
          (1 + ‖velocity zi - vk‖) *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) ∂volume := by
    rw [← integral_const_mul]
    congr 1
    funext vk
    dsimp [G]
    ring
  have hbound_final : ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
      ≤ 5400 * Cf * signM row N * (Cv * (1 + ‖velocity zi‖)) := by
    calc ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
        ≤ ∫ vk : Pos, 5400 * Cf * signM row N * G vk *
            ((1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) ∂volume := houter
      _ = 5400 * Cf * signM row N *
            ∫ vk : Pos, (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
              (1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) ∂volume := hmaj_eq
      _ ≤ 5400 * Cf * signM row N * (Cv * (1 + ‖velocity zi‖)) := by
          apply mul_le_mul_of_nonneg_left _ hconst_nonneg
          exact hCvbound
  rw [hiter]
  calc ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
      ≤ 5400 * Cf * signM row N * (Cv * (1 + ‖velocity zi‖)) := hbound_final
    _ = C * (1 + ‖velocity zi‖) * signM row N := by dsimp [C]; ring


lemma phase_prod_rpow_le (x v : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (1 + phaseNormSq ((x, v) : Phase)) ^ (-(2 * r)) ≤
      (1 + ‖x‖ ^ 2) ^ (-r) * (1 + ‖v‖ ^ 2) ^ (-r) := by
  simp only [phaseNormSq]
  set a := ‖x‖ ^ 2
  set b := ‖v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hA : 0 < 1 + a := by positivity
  have hB : 0 < 1 + b := by positivity
  have hAB : 0 < 1 + (a + b) := by positivity
  have hsq : (1 + a) * (1 + b) ≤ (1 + (a + b)) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hstep : (((1 + (a + b)) ^ (2 : ℕ) : ℝ)) ^ (-r) ≤ ((1 + a) * (1 + b)) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith : -r ≤ 0)
  calc (1 + (a + b)) ^ (-(2 * r))
      = (((1 + (a + b)) ^ (2 : ℕ) : ℝ)) ^ (-r) := by
        rw [show -(2 * r) = (2 : ℝ) * (-r) by ring, Real.rpow_mul hAB.le,
          Real.rpow_ofNat]
    _ ≤ ((1 + a) * (1 + b)) ^ (-r) := hstep
    _ = (1 + a) ^ (-r) * (1 + b) ^ (-r) := Real.mul_rpow hA.le hB.le

lemma phase_velocity_weight_integral_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ s ∈ profileTimeInterval T,
      Integrable (fun z : Phase => f s z * (1 + ‖velocity z‖)) volume ∧
      (∫ z : Phase, f s z * (1 + ‖velocity z‖) ∂volume) ≤ Cw := by
  obtain ⟨Cd, hCd0, hCd⟩ := hf.toBaseProfile.schwartz.bound 0 10
  let M : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
  have hMint : Integrable M volume := by
    change Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume
    exact RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  let IM : ℝ := ∫ v : Pos, M v ∂volume
  have hIM0 : 0 ≤ IM := integral_nonneg (fun v => Real.rpow_nonneg (by positivity) _)
  let Cw : ℝ := 2 * Cd * IM ^ 2
  have hCw0 : 0 ≤ Cw := by
    dsimp [Cw]
    exact mul_nonneg (mul_nonneg (by norm_num) hCd0) (sq_nonneg IM)
  refine ⟨Cw, hCw0, ?_⟩
  intro s hs
  have hPhaseInt : Integrable (fun z : Phase => M z.1 * M z.2) volume := by
    exact hMint.mul_prod hMint
  have hMajorInt : Integrable (fun z : Phase => 2 * Cd * (M z.1 * M z.2)) volume :=
    hPhaseInt.const_mul _
  have hfpos : ∀ z : Phase, 0 < f s z := hf.toBaseProfile.positive s hs
  have hmeas : AEStronglyMeasurable (fun z : Phase => f s z * (1 + ‖velocity z‖)) volume := by
    have hc : Continuous (fun z : Phase => f s z) :=
      (hf.toBaseProfile.toC2.contDiff_two s hs).continuous
    have hv : Continuous (fun z : Phase => 1 + ‖velocity z‖) := by
      have hvel : Continuous (fun z : Phase => velocity z) := continuous_snd
      exact continuous_const.add hvel.norm
    exact (hc.mul hv).aestronglyMeasurable
  have hpt : ∀ z : Phase, ‖f s z * (1 + ‖velocity z‖)‖ ≤ 2 * Cd * (M z.1 * M z.2) := by
    intro z
    have hdec := hCd s hs z
    rw [norm_iteratedFDeriv_zero] at hdec
    have hbr_pos : 0 < japaneseBracket z := japaneseBracket_pos z
    have hj : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    have hbase : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
    have hj10 : japaneseBracket z ^ 10 = (1 + phaseNormSq z) ^ 5 := by
      calc japaneseBracket z ^ 10 = (japaneseBracket z ^ 2) ^ 5 := by ring
        _ = (1 + phaseNormSq z) ^ 5 := by rw [hj]
    have hf_le : f s z ≤ Cd * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
      have hdec1 : (1 + phaseNormSq z) ^ 5 * ‖f s z‖ ≤ Cd := by
        simpa [hj10] using hdec
      have h5pos : 0 < (1 + phaseNormSq z) ^ 5 := pow_pos hbase 5
      have hdiv : ‖f s z‖ ≤ Cd / (1 + phaseNormSq z) ^ 5 := by
        rw [le_div_iff₀ h5pos]
        simpa [mul_comm] using hdec1
      have hfabs : ‖f s z‖ = f s z := by
        rw [Real.norm_eq_abs, abs_of_pos (hfpos z)]
      rw [hfabs] at hdiv
      have hrw : Cd / (1 + phaseNormSq z) ^ 5 = Cd * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
        rw [Real.rpow_neg hbase.le]
        rw [show (1 + phaseNormSq z) ^ (5 : ℝ) = (1 + phaseNormSq z) ^ 5 from
          Real.rpow_natCast _ 5]
        ring
      rwa [hrw] at hdiv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfpos z).le (by positivity))]
    have hle1 : 1 + ‖velocity z‖ ≤ 2 * japaneseBracket z := by
      have hvle : ‖velocity z‖ ≤ japaneseBracket z := by
        have hsq : ‖velocity z‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
          rw [japaneseBracket_sq]
          unfold phaseNormSq
          simp only [velocity]
          nlinarith [sq_nonneg ‖z.1‖]
        have h1 : 0 ≤ ‖velocity z‖ := norm_nonneg _
        have h2 : 0 ≤ japaneseBracket z := hbr_pos.le
        nlinarith
      have h1 := one_le_japaneseBracket z
      linarith
    have hjb_le : japaneseBracket z ≤ 1 + phaseNormSq z := by
      have h1 : 1 ≤ 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
      have hsquare : japaneseBracket z ^ 2 ≤ (1 + phaseNormSq z) ^ 2 := by
        rw [hj]
        nlinarith
      have hnonneg : 0 ≤ japaneseBracket z := hbr_pos.le
      nlinarith
    have hmid : (1 + phaseNormSq z) ^ (-5 : ℝ) * japaneseBracket z ≤
        (1 + phaseNormSq z) ^ (-4 : ℝ) := by
      calc (1 + phaseNormSq z) ^ (-5 : ℝ) * japaneseBracket z
          ≤ (1 + phaseNormSq z) ^ (-5 : ℝ) * (1 + phaseNormSq z) :=
            mul_le_mul_of_nonneg_left hjb_le (Real.rpow_nonneg hbase.le _)
        _ = (1 + phaseNormSq z) ^ (-5 : ℝ) * (1 + phaseNormSq z) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (1 + phaseNormSq z) ^ ((-5 : ℝ) + 1) := (Real.rpow_add hbase (-5) 1).symm
        _ = (1 + phaseNormSq z) ^ (-4 : ℝ) := by norm_num
    have hweight : f s z * (1 + ‖velocity z‖) ≤ 2 * Cd * (M z.1 * M z.2) := by
      calc f s z * (1 + ‖velocity z‖)
          ≤ (Cd * (1 + phaseNormSq z) ^ (-5 : ℝ)) * (2 * japaneseBracket z) :=
            mul_le_mul hf_le hle1 (by positivity) (by positivity)
        _ = 2 * Cd * ((1 + phaseNormSq z) ^ (-5 : ℝ) * japaneseBracket z) := by ring
        _ ≤ 2 * Cd * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
            apply mul_le_mul_of_nonneg_left hmid (by positivity)
        _ ≤ 2 * Cd * (M z.1 * M z.2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hprod2 := phase_prod_rpow_le z.1 z.2 (r := 2) (by norm_num)
            have h := hprod2
            rw [show (-(2 * 2 : ℝ)) = (-4 : ℝ) by norm_num] at h
            simpa [M] using h
    exact hweight
  have hmain_int : Integrable (fun z : Phase => f s z * (1 + ‖velocity z‖)) volume :=
    hMajorInt.mono' hmeas (Filter.Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using hpt z)
  refine ⟨hmain_int, ?_⟩
  have hpt' : ∀ z : Phase, f s z * (1 + ‖velocity z‖) ≤ 2 * Cd * (M z.1 * M z.2) := by
    intro z
    have h := hpt z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfpos z).le (by positivity))] at h
    exact h
  have hle := integral_mono hmain_int hMajorInt hpt'
  have hIntMaj : ∫ z : Phase, 2 * Cd * (M z.1 * M z.2) ∂volume = 2 * Cd * IM ^ 2 := by
    rw [show (fun z : Phase => 2 * Cd * (M z.1 * M z.2)) =
        fun z : Phase => (2 * Cd) * (M z.1 * M z.2) from rfl]
    rw [integral_const_mul]
    have hvol : (volume : Measure Phase) = (volume : Measure Pos).prod volume :=
      MeasureTheory.Measure.volume_eq_prod Pos Pos
    rw [hvol, integral_prod_mul]
    dsimp [IM]
    ring
  rw [hIntMaj] at hle
  exact hle


end RieszChaos
