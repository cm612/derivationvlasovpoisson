module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def cappedB {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : ℝ :=
  min 1 (I.Bker E back I.d z z')

theorem capped_d_ge_inv {N : ℕ} (I : Step N) (hN : 2 ≤ N) (hI : I.Scales) :
    (N:ℝ)^(-1:ℝ) ≤ I.d := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rcases hI with h|h|h <;> rw [h.2] <;> simp only [scd,scd1,powScale] <;>
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

set_option maxHeartbeats 700000 in
theorem capped_B_mean {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2 ≤ N) (hI : I.Scales)
    (back : Bool) (z : Phase) :
    let μ := RepulsiveChaos.markLaw E.f (I.from' back)
    (Measurable (fun z' => cappedB I E back z z')) ∧
    (∀ z', 0 ≤ cappedB I E back z z' ∧ cappedB I E back z z' ≤ 1) ∧
    ∫⁻ z', ENNReal.ofReal (cappedB I E back z z') ∂μ ≤ ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N) := by
  obtain ⟨hh,hh1,hd,hdh,_⟩ := miss_step_scales I hN hI
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  let J := Icc I.a I.b
  let ν := (volume : Measure ℝ).restrict J
  haveI : IsFiniteMeasure ν := ⟨by unfold ν J; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hs := miss_padded hE ht (miss_from_mem ht back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs).1
  let k := fun t : ℝ => max I.a (min t I.b)
  have hkm (t : ℝ) : k t∈J := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hkc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hke (t : ℝ) (ht₁ : t∈J) : k t=t := by simp [k,min_eq_left ht₁.2,max_eq_right ht₁.1]
  have hF : Continuous (fun p : Phase × ℝ => I.path E back (k p.2) p.1) := by
    apply continuousOn_univ.mp
    exact hE.flow.joint_continuous.comp
      (((hkc.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun p _ => ⟨miss_padded hE ht (hkm p.2),hs,mem_univ p.1⟩)
  let r := fun p : Phase × ℝ => ‖(I.path E back (k p.2) z).1-(I.path E back (k p.2) p.1).1‖
  have hr : Continuous r := ((hF.comp (continuous_const.prodMk continuous_snd)).fst.sub hF.fst).norm
  let g := fun p : Phase × ℝ => ((max I.d (r p))^3)⁻¹
  let g' := fun p : Phase × ℝ => ((I.d+r p)^3)⁻¹
  have hg : Measurable g := by unfold g; fun_prop
  have hg' : Measurable g' := by unfold g'; fun_prop
  have hg0 (p : Phase × ℝ) : 0 ≤ g p := by unfold g; positivity
  have hgB (p : Phase × ℝ) : g p ≤ (I.d^3)⁻¹ := by unfold g; apply inv_anti₀ (by positivity); gcongr; exact le_max_left _ _
  have hgg (p : Phase × ℝ) : g p ≤ 8*g' p := by
    unfold g g'
    have hm : I.d+r p ≤ 2*max I.d (r p) := by linarith [le_max_left I.d (r p),le_max_right I.d (r p)]
    have hpos : 0 < max I.d (r p) := hd.trans_le (le_max_left _ _)
    have hp : 0 < I.d+r p := add_pos_of_pos_of_nonneg hd (norm_nonneg _)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hp 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hpos 3)).2
    have h := pow_le_pow_left₀ hp.le hm 3
    nlinarith
  let B := 8*(8*coarseMassK Cf cf*(Real.logb 2 (1/I.d)+2)+1)
  have hB : ∀ᵐ v ∂ν, ∫⁻ z', ENNReal.ofReal (g (z',v)) ∂μ ≤ ENNReal.ofReal B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with v hv
    let d := fun z' : Phase => ‖(I.path E back v z).1-(I.path E back v z').1‖
    have hc := coarse_reference_transport hE.data hE.flow hs (miss_padded hE ht hv)
    have hdm : Measurable d := (measurable_const.sub hc.1.measurable.fst).norm
    have hbb := coarse_static_cube μ d hdm (fun _ => norm_nonneg _) I.d (coarseMassK Cf cf) hd (hdh.trans hh1)
      (coarseMassK_nonneg Cf cf hE.data.C_pos.le)
      (fun R hR _ => by
        have hm := coarse_one_mass hE.data hE.flow hs (miss_padded hE ht hv) μ 1 one_pos.le (by simp [μ])
          (I.path E back v z).1 R (hd.trans_le hR)
        simpa only [one_mul,d,Step.path] using hm)
    have he (z' : Phase) : g' (z',v)=((I.d+d z')^3)⁻¹ := by simp [g',r,d,hke v hv]
    calc
      _ ≤ ∫⁻ z', ENNReal.ofReal (8*g' (z',v)) ∂μ := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hgg (z',v))
      _ = ENNReal.ofReal 8 * ∫⁻ z', ENNReal.ofReal (((I.d+d z')^3)⁻¹) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),he]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by unfold B; rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]; gcongr
  have hv := coarse_row_tonelli μ ν g hg hg0 _ hgB _ hB
  let Q := charge N/I.h
  have hQ : 0 ≤ Q := by unfold Q charge; positivity
  have hB_eq (z' : Phase) : I.Bker E back I.d z z'=Q*∫ v,g (z',v) ∂ν := by
    unfold Step.Bker Q ν J
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    simp only [g,r,hke v hv]
  have hBm : Measurable (fun z' => I.Bker E back I.d z z') := by
    simp_rw [hB_eq]
    exact measurable_const.mul (hg.stronglyMeasurable.integral_prod_right'.measurable)
  have hB0 (z' : Phase) : 0 ≤ I.Bker E back I.d z z' := by
    rw [hB_eq]
    exact mul_nonneg hQ (integral_nonneg fun v => hg0 (z',v))
  refine ⟨measurable_const.min hBm,fun z' => ⟨le_min zero_le_one (hB0 z'),min_le_left _ _⟩,?_⟩
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hdN := capped_d_ge_inv I hN hI
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.logb 2 (1/I.d) ≤ 2*logScale N := by
    have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
      linarith
    have hdiv : 1/I.d ≤ (N:ℝ) := by
      rw [Real.rpow_neg_one] at hdN
      exact (div_le_iff₀ hd).mpr (by have h := mul_le_mul_of_nonneg_right hdN hn.le; rw [inv_mul_cancel₀ hn.ne'] at h; linarith)
    unfold Real.logb
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    have h1 := Real.log_le_log (by positivity : 0 < 1/I.d) hdiv
    have h2 : Real.log (N:ℝ) ≤ logScale N := by
      unfold logScale RepulsiveChaos.logScale
      exact Real.log_le_log hn (by linarith)
    nlinarith
  have hC := coarseMassK_nonneg Cf cf hE.data.C_pos.le
  have hBsmall : B ≤ (256*coarseMassK Cf cf+8)*logScale N := by unfold B; nlinarith [mul_le_mul_of_nonneg_left hlog hC,mul_le_mul_of_nonneg_left hL hC]
  have hν : ν univ≤ENNReal.ofReal I.h := by unfold ν J; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal ht.length
  have hlog0 : 0≤Real.logb 2 (1/I.d) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hd).mpr (by simpa using hdh.trans hh1))
  have hB0' : 0≤B := by unfold B; positivity
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal (I.Bker E back I.d z z') ∂μ := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal Q * ∫⁻ z', ENNReal.ofReal (∫ v,g (z',v) ∂ν) ∂μ := by
      simp_rw [hB_eq,ENNReal.ofReal_mul hQ]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Q*(ENNReal.ofReal B*ν univ) := by gcongr
    _ ≤ ENNReal.ofReal Q*(ENNReal.ofReal B*ENNReal.ofReal I.h) := by gcongr
    _ = ENNReal.ofReal (B*charge N) := by rw [←ENNReal.ofReal_mul hB0',←ENNReal.ofReal_mul hQ]; congr 1; unfold Q; field_simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBsmall (by unfold charge; positivity))

end ChaosF.Proofs
