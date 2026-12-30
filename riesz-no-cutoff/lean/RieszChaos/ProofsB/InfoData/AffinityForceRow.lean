module
public import RieszChaos.Information.FixedDefs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

/-! The local force moment from TailLocalization, with the centre
quantifier moved after the uniform radial constant and no
PathLossProfile assumptions.  This is the true uncut force. -/

theorem w1_lintegral_position_density {q : Phase → ℝ} (hq : Measurable q)
    {G : Pos → ENNReal} (hG : Measurable G) :
    (∫⁻ z : Phase, G (position z) ∂(oneParticleMeasure q)) =
      ∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) := by
  have hq' : Measurable fun z : Phase => ENNReal.ofReal (q z) :=
    ENNReal.measurable_ofReal.comp hq
  have hGpos : Measurable fun z : Phase => G (position z) := hG.comp measurable_fst
  unfold oneParticleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hq' hGpos]
  rw [Measure.volume_eq_prod]
  change (∫⁻ z : Phase, ENNReal.ofReal (q z) * G (position z) ∂(volume.prod volume)) = _
  rw [lintegral_prod (fun z : Phase => ENNReal.ofReal (q z) * G (position z))
    (hq'.mul hGpos).aemeasurable]
  congr 1
  funext x
  have hqslice : Measurable fun v : Pos => ENNReal.ofReal (q (x, v)) :=
    hq'.comp (measurable_const.prodMk measurable_id)
  have heq : (fun v : Pos => ENNReal.ofReal (q (x, v)) * G (position (x, v))) =
      fun v : Pos => ENNReal.ofReal (q (x, v)) * G x := by
    rfl
  rw [heq, lintegral_mul_const _ hqslice, mul_comm]

lemma w1_integrableOn_riesz_ball {p : ℝ} (hp : p < (3 : ℝ) / 2) :
    IntegrableOn (fun x : Pos => (‖x‖ ^ (-(2 : ℝ))) ^ p) (Metric.ball (0 : Pos) 1) volume := by
  let f : ℝ → ℝ := fun y =>
    Set.indicator (Set.Iio (1 : ℝ)) (fun y => (y ^ (-(2 : ℝ))) ^ p) y
  have hiff := MeasureTheory.integrable_fun_norm_addHaar (E := Pos) (F := ℝ)
    (μ := (volume : Measure Pos)) (f := f)
  have hfin : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hEq : (Metric.ball (0 : Pos) 1).indicator
        (fun x : Pos => (‖x‖ ^ (-(2 : ℝ))) ^ p) = fun x : Pos => f ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < 1
    · have hxb : x ∈ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
    · have hxb : x ∉ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
  rw [← integrable_indicator_iff measurableSet_ball, hEq, hiff]
  have hR : (fun y : ℝ => y ^ (Module.finrank ℝ Pos - 1) • f y)
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        Set.indicator (Set.Iio (1 : ℝ)) (fun y : ℝ => y ^ (2 - 2 * p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := hy
    rw [hfin]
    by_cases hylt : y < 1
    · simp only [f, Set.indicator_of_mem (show y ∈ Set.Iio (1 : ℝ) from hylt),
        smul_eq_mul]
      rw [show (3 - 1 : ℕ) = 2 by norm_num]
      rw [← Real.rpow_mul hypos.le (-(2 : ℝ)) p]
      rw [← Real.rpow_two, ← Real.rpow_add hypos]
      congr 1
      ring
    · have hnot : y ∉ Set.Iio (1 : ℝ) := hylt
      simp [f, hnot]
  rw [integrableOn_congr_fun_ae hR]
  rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet]
  have hinter : Set.Iio (1 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext y; constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  rw [hinter]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2 (by linarith)

/-- The norm of the Coulomb kernel `K(x)=|x|^{-2}x/|x|` is `|x|^{-2}` (with
the total convention at the origin). -/
lemma w1_coulomb_norm (x : Pos) : ‖rieszKernel 2 x‖ = ‖x‖ ^ (-(2 : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    simp [rieszKernel_zero]
  · exact norm_rieszKernel 2 hx

lemma w1_norm_rpow_neg_two_pow {p : ℝ} (hp : 0 < p) (x : Pos) :
    (‖x‖ ^ (-(2 : ℝ))) ^ p = ‖x‖ ^ (-(2 * p)) := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (show -(2 * p) ≠ 0 by nlinarith)]
  · rw [← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring

lemma w1_coulomb_norm_rpow {p : ℝ} (hp : 0 < p) (x : Pos) :
    ‖rieszKernel 2 x‖ ^ p = ‖x‖ ^ (-(2 * p)) := by
  rw [w1_coulomb_norm]
  exact w1_norm_rpow_neg_two_pow hp x

theorem w1_kernel_row_of_marginal {q : Phase → ℝ} (hq : Measurable q)
    {p : ℝ} (hp0 : 0 < p) (hp32 : p < (3 : ℝ) / 2)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ 1)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x0 : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel 2 (x0 - position z)‖ ^ p)
          ∂(oneParticleMeasure q)) ≤ ENNReal.ofReal (M * C + 1) := by
  let rad : ℝ := ∫ u in Metric.ball (0 : Pos) 1, ‖u‖ ^ (-(2 * p))
  have hrad_int : IntegrableOn (fun u : Pos => ‖u‖ ^ (-(2 * p))) (Metric.ball (0 : Pos) 1) volume := by
    have hbase := w1_integrableOn_riesz_ball (p := p) hp32
    refine hbase.congr_fun ?_ measurableSet_ball
    intro u _
    exact w1_norm_rpow_neg_two_pow hp0 u
  have hrad0 : 0 ≤ rad := by
    refine integral_nonneg fun u => ?_
    exact Real.rpow_nonneg (norm_nonneg u) _
  refine ⟨rad,hrad0,?_⟩
  intro x0
  let G : Pos → ENNReal := fun x => ENNReal.ofReal (‖rieszKernel 2 (x0 - x)‖ ^ p)
  have hG : Measurable G := by
    have hmeas : Measurable fun x : Pos => ‖x0 - x‖ ^ (-(2 * p)) :=
      ((continuous_const.sub continuous_id).norm.measurable).pow_const _
    refine ENNReal.measurable_ofReal.comp ?_
    convert hmeas using 1
    funext x
    exact w1_coulomb_norm_rpow hp0 (x0 - x)
  have hG_eq_rpow : ∀ x : Pos, G x = ENNReal.ofReal (‖x0 - x‖ ^ (-(2 * p))) := by
    intro x; simp [G, w1_coulomb_norm_rpow hp0]
  let rho : Pos → ENNReal := fun x => ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))
  have hmarg' : ∀ x, rho x ≤ ENNReal.ofReal M := hmarg
  have hsplit :
      (∫⁻ x : Pos, G x * rho x) =
        (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) +
        (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) := by
    rw [← lintegral_add_compl (fun x => G x * rho x) measurableSet_ball]
  rw [w1_lintegral_position_density hq hG, hsplit]
  -- near ball bound
  have hnear : (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) ≤
      ENNReal.ofReal (M * rad) := by
    have h1 : (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) ≤
        ∫⁻ x : Pos in Metric.ball x0 1, G x * ENNReal.ofReal M := by
      refine lintegral_mono_ae ?_
      filter_upwards with x
      gcongr
      exact hmarg' x
    have h2 : (∫⁻ x : Pos in Metric.ball x0 1, G x * ENNReal.ofReal M) =
        (∫⁻ x : Pos in Metric.ball x0 1, G x) * ENNReal.ofReal M := by
      rw [lintegral_mul_const _ hG]
    have h3 : (∫⁻ x : Pos in Metric.ball x0 1, G x) = ENNReal.ofReal rad := by
      let B : Pos → ENNReal := fun u => ENNReal.ofReal (‖u‖ ^ (-(2 * p)))
      have hB : Measurable B := by
        exact ENNReal.measurable_ofReal.comp ((continuous_norm.measurable).pow_const _)
      have hG_shift : ∀ x : Pos, G x = B (x0 - x) := by
        intro x
        simp [G, B, hG_eq_rpow]
      have hind : (Metric.ball x0 1).indicator G =
          fun x : Pos => (Metric.ball (0 : Pos) 1).indicator B (x0 - x) := by
        funext x
        by_cases hx : x ∈ Metric.ball x0 1
        · have hux : x0 - x ∈ Metric.ball (0 : Pos) 1 := by
            have hx' : dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx'
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hux, hG_shift x]
        · have hux : x0 - x ∉ Metric.ball (0 : Pos) 1 := by
            have hx' : ¬ dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx'
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hux]
      have htrans : (∫⁻ x : Pos, (Metric.ball x0 1).indicator G x) =
          ∫⁻ x : Pos, (Metric.ball (0 : Pos) 1).indicator B x := by
        rw [hind]
        exact lintegral_sub_left_eq_self
          (fun u : Pos => (Metric.ball (0 : Pos) 1).indicator B u) x0
      have hballB : (∫⁻ u : Pos in Metric.ball (0 : Pos) 1, B u) = ENNReal.ofReal rad := by
        have hnn : 0 ≤ᵐ[(volume.restrict (Metric.ball (0 : Pos) 1))]
            (fun u : Pos => ‖u‖ ^ (-(2 * p))) :=
          Eventually.of_forall fun u => Real.rpow_nonneg (norm_nonneg u) _
        have h := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Metric.ball (0 : Pos) 1))
          hrad_int hnn
        simpa [B, rad] using h.symm
      calc
        (∫⁻ x : Pos in Metric.ball x0 1, G x)
            = ∫⁻ x : Pos, (Metric.ball x0 1).indicator G x := by
              rw [lintegral_indicator measurableSet_ball]
        _ = ∫⁻ x : Pos, (Metric.ball (0 : Pos) 1).indicator B x := htrans
        _ = ∫⁻ u : Pos in Metric.ball (0 : Pos) 1, B u := by
              rw [lintegral_indicator measurableSet_ball]
        _ = ENNReal.ofReal rad := hballB
    calc
      (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x)
          ≤ (∫⁻ x : Pos in Metric.ball x0 1, G x) * ENNReal.ofReal M := by
            rw [← h2]; exact h1
      _ = ENNReal.ofReal rad * ENNReal.ofReal M := by rw [h3]
      _ = ENNReal.ofReal (M * rad) := by
            rw [← ENNReal.ofReal_mul hrad0, mul_comm rad M]
  -- far complement bound
  have hfar : (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) ≤ 1 := by
    have h1 : (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) ≤
        ∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, rho x := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hdist : 1 ≤ ‖x0 - x‖ := by
        have hx' : ¬ dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
        have hge : 1 ≤ dist x x0 := le_of_not_gt hx'
        rwa [dist_eq_norm, norm_sub_rev] at hge
      have hKle : ‖rieszKernel 2 (x0 - x)‖ ≤ 1 := by
        rw [w1_coulomb_norm]
        exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
      have hGle : G x ≤ 1 := by
        refine ENNReal.ofReal_le_one.mpr ?_
        have hpow : ‖rieszKernel 2 (x0 - x)‖ ^ p ≤ 1 :=
          Real.rpow_le_one (norm_nonneg _) hKle hp0.le
        exact hpow
      calc G x * rho x ≤ 1 * rho x := by gcongr
        _ = rho x := one_mul _
    calc
      (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x)
          ≤ (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, rho x) := h1
      _ ≤ ∫⁻ x : Pos, rho x := by
            simpa using (lintegral_mono_set (μ := volume) (f := rho)
              (s := (Metric.ball x0 1)ᶜ) (t := Set.univ) (Set.subset_univ _))
      _ ≤ 1 := hmass
  calc
    (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) +
        (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x)
        ≤ ENNReal.ofReal (M * rad) + 1 := add_le_add hnear hfar
    _ = ENNReal.ofReal (M * rad + 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg hM0 hrad0) zero_le_one]
    _ = ENNReal.ofReal (M * rad + 1) := rfl

end RieszChaos.ProofsB

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

/-- Rapid decay through order zero dominates the reference
density (both comparison choices) by a single multiple of W,
uniformly in time and population. Only *one* factor is compared;
the remaining coordinates of the product law are not enlarged. -/
theorem w1_fixedQ_W_dom {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x) :
    ∃ B : ℝ,1≤B ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),
      t∈fixedTimeInterval T→∀ z, fixedQ choice (fixedDatumProfile x) N t z≤B*fixedW z := by
  obtain ⟨C,hC,hdec⟩ := hx.rapid_decay 0 (by omega) 8
  let B := 1+C*Real.pi^3/6
  have hB : 1≤B := by
    unfold B
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨B,hB,?_⟩
  intro choice N t ht z
  have hd := hdec t ht z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (hx.positive t ht z).le] at hd
  have hp : 0<(japaneseBracket z)^8 := pow_pos (japaneseBracket_pos z) _
  have hF : fixedDatumProfile x t z≤B*fixedW z := by
    unfold fixedW
    have h₁ : C/(japaneseBracket z)^8≤B*(6/Real.pi^3/(japaneseBracket z)^8) := by
      have h₂ : C≤B*(6/Real.pi^3) := by
        unfold B
        field_simp [Real.pi_ne_zero]
        nlinarith [Real.pi_pos]
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right h₂ hp.le
    exact ((le_div_iff₀ hp).2 (by simpa only [mul_comm] using hd)).trans h₁
  cases choice with
  | pure => exact hF
  | mixture =>
    rw [fixedQ_mixture]
    have hW : fixedW z≤B*fixedW z := le_mul_of_one_le_left (fixedW_pos z).le hB
    calc
      _ ≤ (1-(N:ℝ)⁻¹)*(B*fixedW z)+(N:ℝ)⁻¹*(B*fixedW z) :=
        add_le_add (mul_le_mul_of_nonneg_left hF (one_sub_inv_nat_nonneg N))
          (mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr (Nat.cast_nonneg N)))
      _ = _ := by ring

/-- Uniform one-coordinate row of the singular force against W. -/
theorem w1_fixedW_force_row :
    ∃ C : ℝ,0≤C ∧ ∀ x : Pos,
      ∫⁻ z : Phase,ENNReal.ofReal ‖rieszKernel 2 (x-position z)‖ ∂oneParticleMeasure fixedW≤ENNReal.ofReal C := by
  obtain ⟨M,hM,hmar⟩ := fixedWMarginal_bounded
  have hmar' (x : Pos) : ∫⁻ v : Pos,ENNReal.ofReal (fixedW (x,v))≤ENNReal.ofReal M := by
    have hi : Integrable (fun v : Pos=>fixedW (x,v)) := by
      apply (integrable_one_add_norm_sq_neg_two.const_mul ((6/Real.pi^3)*(1+‖x‖^2)^(-2:ℝ))).mono'
      · exact (fixedW_continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards with v
        rw [Real.norm_of_nonneg (fixedW_pos (x,v)).le]
        simpa [abs_of_nonneg (fixedW_pos (x,v)).le, mul_assoc] using fixedW_le_prod_majorant (x,v)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>(fixedW_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hmar x))
  have hm : (∫⁻ x : Pos,∫⁻ v : Pos,ENNReal.ofReal (fixedW (x,v)))≤1 := by
    have hm' : Measurable (fun z : Phase=>ENNReal.ofReal (fixedW z)) := ENNReal.measurable_ofReal.comp fixedW_measurable
    rw [←lintegral_prod _ hm'.aemeasurable,←Measure.volume_eq_prod,
      ←ofReal_integral_eq_lintegral_ofReal fixedW_integrable (ae_of_all _ fun _=>(fixedW_pos _).le),
      fixedW_integral_one]
    simp
  obtain ⟨R,hR,h⟩ := w1_kernel_row_of_marginal fixedW_measurable (p:=1) (by norm_num) (by norm_num) hM hmar' hm
  exact ⟨M*R+1,by positivity,fun x=>by simpa using h x⟩

/-- Row bound for the actual reference law q_t. Domination of
one coordinate by W suffices, without exponentiating the
comparison constant over N. -/
theorem w1_fixedQ_force_row {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),
      t∈fixedTimeInterval T→∀ y : Pos,
      ∫⁻ z : Phase,ENNReal.ofReal ‖rieszKernel 2 (y-position z)‖
        ∂oneParticleMeasure (fixedQ choice (fixedDatumProfile x) N t)≤ENNReal.ofReal C := by
  obtain ⟨B,hB,hdom⟩ := w1_fixedQ_W_dom hx
  obtain ⟨C,hC,hrow⟩ := w1_fixedW_force_row
  refine ⟨B*C,by positivity,?_⟩
  intro choice N t ht y
  let q := fixedQ choice (fixedDatumProfile x) N t
  let K := fun z : Phase=>ENNReal.ofReal ‖rieszKernel 2 (y-position z)‖
  have hq : Measurable q := by
    cases choice
    · exact (hx.contDiff_time t ht).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time t ht).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hK : Measurable K := by
    unfold K
    simp_rw [w1_coulomb_norm]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_const.sub continuous_fst).norm.measurable).pow_const _)
  change ∫⁻ z,K z ∂oneParticleMeasure q≤_
  unfold oneParticleMeasure
  have hq' : Measurable (fun z : Phase=>ENNReal.ofReal (q z)) := ENNReal.measurable_ofReal.comp hq
  rw [lintegral_withDensity_eq_lintegral_mul _ hq' hK]
  have hW : Measurable (fun z=>ENNReal.ofReal (fixedW z)*K z) :=
    (ENNReal.measurable_ofReal.comp fixedW_measurable).mul hK
  calc
    _ ≤ ∫⁻ z,ENNReal.ofReal B*(ENNReal.ofReal (fixedW z)*K z) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (q z)*K z≤ENNReal.ofReal B*(ENNReal.ofReal (fixedW z)*K z)
      rw [←mul_assoc,←ENNReal.ofReal_mul (zero_le_one.trans hB)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdom choice N t ht z)) bot_le
    _ = ENNReal.ofReal B*(∫⁻ z,ENNReal.ofReal (fixedW z)*K z) := by rw [lintegral_const_mul _ hW]
    _ ≤ ENNReal.ofReal B*ENNReal.ofReal C := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      have H := hrow y
      unfold oneParticleMeasure at H
      have hW' : Measurable (fun z : Phase=>ENNReal.ofReal (fixedW z)) := ENNReal.measurable_ofReal.comp fixedW_measurable
      rw [lintegral_withDensity_eq_lintegral_mul _ hW' hK] at H
      exact H
    _ = _ := by rw [←ENNReal.ofReal_mul (zero_le_one.trans hB)]

end RieszChaos.ProofsB
