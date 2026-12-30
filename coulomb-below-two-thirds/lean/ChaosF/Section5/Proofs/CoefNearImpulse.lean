module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CoefNearMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- Absolute near impulse on the full nominal interval, before
capping it at the clipping threshold plus the exterior cap. -/
noncomputable def coefNearAbs (χ : ℝ→ℝ) (E : Env) (N : ℕ) (h d t : ℝ) (x y : Phase) : ℝ :=
  charge N*(∫ u in (t-h)..t,‖radialForce χ (E.K N) (d/4) ((E.φ u t x).1-(E.φ u t y).1)‖)

theorem coef_near_abs_meas {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hε : 0 < E.ε N) {h d t : ℝ}
    (hh : 0 < h) (ht : t∈paddedWindow E.T pad) (hc : t-h∈paddedWindow E.T pad) :
    Measurable (Function.uncurry (coefNearAbs χ E N h d t)) := by
  let c := t-h
  let cl := fun u=>max c (min u t)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclW (u : ℝ) : cl u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out hc ht ⟨le_max_left _ _,max_le (by unfold c; linarith) (min_le_right _ _)⟩
  have hJ : Continuous (fun p : (Phase×Phase)×ℝ=>E.φ (cl p.2) t p.1.1) :=
    hE.flow.joint_continuous.comp_continuous
      ((hcl.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst.fst))
      (fun p=>⟨hclW _,ht,mem_univ _⟩)
  have hJ' : Continuous (fun p : (Phase×Phase)×ℝ=>E.φ (cl p.2) t p.1.2) :=
    hE.flow.joint_continuous.comp_continuous
      ((hcl.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst.snd))
      (fun p=>⟨hclW _,ht,mem_univ _⟩)
  have hK : Continuous (radialForce χ (E.K N) (d/4)) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)
  let F := fun p : (Phase×Phase)×ℝ=>‖radialForce χ (E.K N) (d/4) ((E.φ (cl p.2) t p.1.1).1-(E.φ (cl p.2) t p.1.2).1)‖
  have hF : Measurable F := (hK.comp (hJ.fst.sub hJ'.fst)).norm.measurable
  have hI : Measurable (fun p : Phase×Phase=>∫ u in Ioc c t,F (p,u)) := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable (fun p : Phase×Phase=>charge N*(∫ u in Ioc c t,F (p,u))) := measurable_const.mul hI
  have he : Function.uncurry (coefNearAbs χ E N h d t)=(fun p : Phase×Phase=>charge N*(∫ u in Ioc c t,F (p,u))) := by
    funext p
    unfold coefNearAbs Function.uncurry
    dsimp only
    rw [intervalIntegral.integral_of_le (by linarith : t-h≤t)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    unfold F cl c
    dsimp only
    rw [min_eq_left hu.2,max_eq_right hu.1.le]
  rw [he]
  exact hM

/-- Comparison with the previously checked full absolute envelope;
hence the square moment of the near impulse needs no separate
two-time estimate. -/
theorem coef_near_abs_le {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hε : 0 < E.ε N) {h d t : ℝ}
    (hh : 0 < h) (hd : 0 < d) (ht : t∈paddedWindow E.T pad) (hc : t-h∈paddedWindow E.T pad)
    (x y : Phase) :
    0 ≤ coefNearAbs χ E N h d t x y ∧
      coefNearAbs χ E N h d t x y ≤ coefAbsImpulse E N Cf h t x y := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hK := pointwise_core_cont hE.cut hε
  have hKr : Continuous (radialForce χ (E.K N) (d/4)) := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hC (z : Phase) : ContinuousOn (fun u=>E.φ u t z) (Icc (t-h) t) :=
    fun u hu=>(hE.flow.deriv t ht u ((ordConnected_Ioo).out hc ht hu) z).continuousAt.continuousWithinAt
  have hF := (hK.comp_continuousOn ((hC x).fst.sub (hC y).fst)).norm
  have hR := (hKr.comp_continuousOn ((hC x).fst.sub (hC y).fst)).norm
  unfold coefNearAbs coefAbsImpulse
  refine ⟨mul_nonneg hq (intervalIntegral.integral_nonneg (by linarith) (fun _ _=>norm_nonneg _)),?_⟩
  have he := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : t-h≤t)
    (hR.intervalIntegrable_of_Icc (by linarith)) (hF.intervalIntegrable_of_Icc (by linarith))
    (fun u _=>(coef_near_force_bound hχ hE.cut hε hd ((E.φ u t x).1-(E.φ u t y).1)).1)
  exact (mul_le_mul_of_nonneg_left he hq).trans (le_add_of_nonneg_right (by positivity [hE.data.C_pos.le]))

theorem coef_near_abs_symm (χ : ℝ→ℝ) (E : Env) (N : ℕ) (h d t : ℝ) (x y : Phase) :
    coefNearAbs χ E N h d t x y=coefNearAbs χ E N h d t y x := by
  unfold coefNearAbs
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  change ‖radialForce χ (coreForce E.ζ (E.ε N)) (d/4) ((E.φ u t x).1-(E.φ u t y).1)‖=
    ‖radialForce χ (coreForce E.ζ (E.ε N)) (d/4) ((E.φ u t y).1-(E.φ u t x).1)‖
  rw [show (E.φ u t y).1-(E.φ u t x).1=-((E.φ u t x).1-(E.φ u t y).1) by abel]
  unfold radialForce
  rw [norm_neg,coreForce_neg,smul_neg,norm_neg]

/-- Uniform conditional first moment of the absolute near impulse
on the full nominal interval. -/
theorem coef_near_abs_mean {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hε : 0 < E.ε N) {h d t : ℝ}
    (hh : 0 < h) (hd : 0 < d) (ht : t∈paddedWindow E.T pad) (hc : t-h∈paddedWindow E.T pad) (x : Phase) :
    ∫ y,coefNearAbs χ E N h d t x y ∂(RepulsiveChaos.markLaw E.f t) ≤
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)*charge N*h*d := by
  let μ := RepulsiveChaos.markLaw E.f t
  let ν := volume.restrict (Ioc (t-h) t)
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t ht).1
  haveI : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let K := radialForce χ (E.K N) (d/4)
  have hK : Continuous K := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)
  let F := fun p : ℝ×Phase=>‖K ((E.φ p.1 t x).1-(E.φ p.1 t p.2).1)‖
  have hW : Ioc (t-h) t⊆paddedWindow E.T pad := fun u hu=>(ordConnected_Ioo).out hc ht (Ioc_subset_Icc_self hu)
  have hFm : AEMeasurable F (ν.prod μ) := by
    unfold ν
    rw [im_prod_restrict]
    have hJ : ContinuousOn (fun p : ℝ×Phase=>(E.φ p.1 t x).1-(E.φ p.1 t p.2).1) (Ioc (t-h) t×ˢ univ) :=
      (continuous_fst.comp_continuousOn (im_cont_time hE.flow ht hW x)).sub
        (continuous_fst.comp_continuousOn (im_cont_var hE.flow ht hW))
    exact (hK.comp_continuousOn hJ).norm.aemeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hFb (p : ℝ×Phase) : F p ≤ 2/(E.ε N)^2 := by
    let y := (E.φ p.1 t x).1-(E.φ p.1 t p.2).1
    have hm : 0 < max (E.ε N) ‖y‖ := hε.trans_le (le_max_left _ _)
    exact ((coef_near_force_bound hχ hE.cut hε hd y).1.trans (cap_core_bound hE.cut hε y)).trans
      ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (pow_pos hm 2) (pow_pos hε 2)).2
        (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
  have hFi : Integrable F (ν.prod μ) := Integrable.mono' (integrable_const (2/(E.ε N)^2)) hFm.aestronglyMeasurable
    (ae_of_all _ fun p=>by unfold F; rw [norm_norm]; exact hFb p)
  have hrow (u : ℝ) (hu : u∈Ioc (t-h) t) : ∫ y,F (u,y) ∂μ ≤ (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)*d := by
    have hKf : Measurable (fun w : Phase=>‖K ((E.φ u t x).1-w.1)‖) := (hK.comp (continuous_const.sub continuous_fst)).norm.measurable
    change ∫ y,‖K ((E.φ u t x).1-(E.φ u t y).1)‖ ∂μ ≤ _
    rw [im_transport hE.data hE.flow ht (hW hu) hKf]
    exact coef_near_slice hχ hE hε hd (hW hu) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hM : (∫ y,coefNearAbs χ E N h d t x y ∂μ)=charge N*(∫ y,∫ u,F (u,y) ∂ν ∂μ) := by
    unfold coefNearAbs
    simp_rw [intervalIntegral.integral_of_le (by linarith : t-h≤t),integral_const_mul]
    rfl
  rw [hM,←integral_integral_swap hFi]
  have hI : (∫ u,∫ y,F (u,y) ∂μ ∂ν) ≤ ((3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)*d)*h := by
    change (∫ u in Ioc (t-h) t,∫ y,F (u,y) ∂μ) ≤ _
    calc
      _ ≤ ∫ _ in Ioc (t-h) t,(3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)*d :=
        setIntegral_mono_on hFi.integral_prod_left (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hrow
      _ = _ := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith : t-h≤t)]; ring
  have he := mul_le_mul_of_nonneg_left hI hq
  exact he.trans_eq (by ring)

end ChaosF.Proofs
