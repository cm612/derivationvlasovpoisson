module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FarBMean
public import ChaosF.Section6.Proofs.CoarseSecondRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Bounded reference kernel, with the joint measurability needed by the
pair and triple tuple tests. -/
theorem far_B_basic {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0<I.h) (R : ℝ) (hR : 0<R) (back : Bool) :
    Measurable (Function.uncurry (I.Bker E back R)) ∧
    (∀ z z', 0≤I.Bker E back R z z' ∧ I.Bker E back R z z'≤charge N/R^3) ∧
    (∀ z z', I.Bker E back R z z'=I.Bker E back R z' z) := by
  let J := Icc I.a I.b
  let ν := (volume : Measure ℝ).restrict J
  haveI : IsFiniteMeasure ν := ⟨by unfold ν J; rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let k := fun t : ℝ => max I.a (min t I.b)
  have hkm (t : ℝ) : k t∈J := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hkc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hke (t : ℝ) (ht₁ : t∈J) : k t=t := by simp [k,min_eq_left ht₁.2,max_eq_right ht₁.1]
  have hs := miss_padded hE ht (miss_from_mem ht back)
  have hF : Continuous (fun p : Phase × ℝ => I.path E back (k p.2) p.1) := by
    apply continuousOn_univ.mp
    exact hE.flow.joint_continuous.comp
      (((hkc.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun p _ => ⟨miss_padded hE ht (hkm p.2),hs,mem_univ p.1⟩)
  let g := fun p : (Phase × Phase) × ℝ => (max R ‖(I.path E back (k p.2) p.1.1).1-(I.path E back (k p.2) p.1.2).1‖^3)⁻¹
  have hg : Measurable g := by
    have ha := (hF.comp (show Continuous (fun p : (Phase × Phase) × ℝ => (p.1.1,p.2)) by fun_prop)).measurable.fst
    have hb := (hF.comp (show Continuous (fun p : (Phase × Phase) × ℝ => (p.1.2,p.2)) by fun_prop)).measurable.fst
    exact ((measurable_const.max (ha.sub hb).norm).pow_const _).inv
  have he (z z' : Phase) : I.Bker E back R z z'=charge N/I.h*(∫ v,g ((z,z'),v) ∂ν) := by
    unfold Step.Bker ν J
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    simp [g,hke v hv]
  have hq : 0≤charge N/I.h := by unfold charge; positivity
  refine ⟨?_,?_,?_⟩
  · change Measurable (fun p : Phase × Phase => I.Bker E back R p.1 p.2)
    simp_rw [he]
    exact measurable_const.mul hg.stronglyMeasurable.integral_prod_right'.measurable
  · intro z z'
    have hpt (v : ℝ) : 0≤g ((z,z'),v) ∧ g ((z,z'),v)≤(R^3)⁻¹ := by
      unfold g
      exact ⟨by positivity,inv_anti₀ (by positivity) (pow_le_pow_left₀ hR.le (le_max_left _ _) 3)⟩
    have hi : Integrable (fun v => g ((z,z'),v)) ν := Integrable.of_bound
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hpt v).1]; exact (hpt v).2)
    rw [he]
    refine ⟨mul_nonneg hq (integral_nonneg fun v => (hpt v).1),?_⟩
    have hν : ν univ≤ENNReal.ofReal I.h := by unfold ν J; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal ht.length
    have hmass : (ν univ).toReal≤I.h := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hν
      rwa [ENNReal.toReal_ofReal hh.le] at h
    calc
      _ ≤ charge N/I.h*(∫ _ : ℝ,(R^3)⁻¹ ∂ν) := mul_le_mul_of_nonneg_left (integral_mono hi (integrable_const _) (fun v => (hpt v).2)) hq
      _ = charge N/I.h*((ν univ).toReal*(R^3)⁻¹) := by rw [integral_const]; rfl
      _ ≤ charge N/I.h*(I.h*(R^3)⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass (by positivity)) hq
      _ = _ := by field_simp
  · intro z z'
    unfold Step.Bker
    simp only [norm_sub_rev (I.path E back _ z).1 (I.path E back _ z').1]

set_option maxHeartbeats 700000 in
/-- Conditional inverse-cube second moment. The two-time occupation
estimate is used on the actual time interval (which may be shorter than h). -/
theorem far_B_second {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0<I.h) (hh1 : I.h≤1)
    (hsmall : Cf*I.h^2≤1/4) (R : ℝ) (hR : 0<R) (hR1 : R≤1) (back : Bool) (z : Phase) :
    let μ := RepulsiveChaos.markLaw E.f (I.from' back)
    ∫⁻ z', ENNReal.ofReal ((I.Bker E back R z z')^2) ∂μ ≤
      ENNReal.ofReal (18496*(3*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*charge N^2/(I.h*R^2)) := by
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  let τ := I.b-I.a
  have hτ0 : 0≤τ := sub_nonneg.mpr ht.order
  have hτh : τ≤I.h := ht.length
  let K := 3*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1
  have hK : 0≤K := by unfold K; have hm := coarseMassK_nonneg Cf cf hE.data.C_pos.le; have hc := hE.data.C_pos.le; positivity
  by_cases hτ : 0<τ
  swap
  · have he : I.b=I.a := by unfold τ at *; linarith
    simp only [Step.Bker,he,intervalIntegral.integral_same,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),ENNReal.ofReal_zero,lintegral_zero]
    exact bot_le
  have hτ1 : τ≤1 := hτh.trans hh1
  have he : I.a+τ=I.b := by unfold τ; ring
  have hwin : Icc I.a (I.a+τ) ⊆ paddedWindow E.T pad := by rw [he]; exact miss_padded hE ht
  have hs := miss_padded hE ht (miss_from_mem ht back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs).1
  have hsmall' : Cf*τ^2≤1/4 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0 hτh _) hE.data.C_pos.le).trans hsmall
  obtain ⟨L,hL,_,hsec⟩ := coarse_kernel_second hE.data hE.flow hs hτ hτ1 hwin hsmall' μ 1 one_pos.le (by simp [μ]) z R hR hR1
  rw [he] at hsec
  have hLh : L≤K*I.h := by
    rw [hL]
    simp only [mul_one]
    have hM := coarseMassK_nonneg Cf cf hE.data.C_pos.le
    have hA : 0≤3*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2) := by have hc := hE.data.C_pos.le; positivity
    have h1 := mul_le_mul_of_nonneg_left hτh hA
    have h2 : τ^2≤I.h := by nlinarith [mul_nonneg hτ0 (show 0≤1-τ by linarith)]
    unfold K
    linarith
  let Q := 8*charge N/I.h
  have hQ : 0≤Q := by unfold Q charge; positivity
  let F := fun z' v => ((R+‖(I.path E back v z).1-(I.path E back v z').1‖)^3)⁻¹
  have hF (z' : Phase) : ContinuousOn (F z') (Icc I.a I.b) :=
    ((continuousOn_const.add ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm).pow 3).inv₀
      (fun v _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne')
  have hI (z' : Phase) : IntegrableOn (F z') (Icc I.a I.b) volume := (hF z').integrableOn_Icc
  have hdom (z' : Phase) : I.Bker E back R z z'≤Q*(∫ v in Icc I.a I.b,F z' v) := by
    unfold Step.Bker Q
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
    rw [show 8*charge N/I.h*(∫ v in Icc I.a I.b,F z' v)=charge N/I.h*(∫ v in Icc I.a I.b,8*F z' v) by rw [integral_const_mul]; ring]
    apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
    have hc := (((continuousOn_const.sup' ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm).pow 3).inv₀
      (fun v _ => pow_ne_zero _ (hR.trans_le (le_max_left _ _)).ne'))
    apply setIntegral_mono_on hc.integrableOn_Icc ((hF z').const_mul 8).integrableOn_Icc measurableSet_Icc
    intro v hv
    let d := ‖(I.path E back v z).1-(I.path E back v z').1‖
    have hm : R+d≤2*max R d := by linarith [le_max_left R d,le_max_right R d]
    have hpos : 0 < max R d := hR.trans_le (le_max_left _ _)
    have hp : 0<R+d := add_pos_of_pos_of_nonneg hR (norm_nonneg _)
    change ((max R d)^3)⁻¹≤8*((R+d)^3)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hp 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hpos 3)).2
    have h := pow_le_pow_left₀ hp.le hm 3
    nlinarith
  have hB0 := (far_B_basic I E hE ht hh R hR back).2.1 z
  have hf0 (z' : Phase) (v : ℝ) : 0≤F z' v := by unfold F; positivity
  have hFconv (z' : Phase) :
      ENNReal.ofReal (∫ v in Icc I.a I.b,F z' v) = ∫⁻ v in Icc I.a I.b,ENNReal.ofReal (F z' v) :=
    ofReal_integral_eq_lintegral_ofReal (hI z') (Eventually.of_forall (hf0 z'))
  calc
    _ ≤ ∫⁻ z',ENNReal.ofReal ((Q*(∫ v in Icc I.a I.b,F z' v))^2) ∂μ :=
      lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hB0 z').1 (hdom z') _)
    _ = ENNReal.ofReal (Q^2)*∫⁻ z', (∫⁻ v in Icc I.a I.b,ENNReal.ofReal (F z' v))^2 ∂μ := by
      simp_rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg Q),ENNReal.ofReal_pow (integral_nonneg fun v => hf0 _ v),hFconv]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Q^2)*ENNReal.ofReal (L*(17/R)^2) := by
      gcongr
      exact hsec
    _ = ENNReal.ofReal (Q^2*(L*(17/R)^2)) := by rw [ENNReal.ofReal_mul (sq_nonneg Q)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      change Q^2*(L*(17/R)^2)≤18496*K*charge N^2/(I.h*R^2)
      calc
        _ ≤ Q^2*((K*I.h)*(17/R)^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLh (sq_nonneg _)) (sq_nonneg Q)
        _ = _ := by unfold Q; field_simp; ring)
end ChaosF.Proofs
