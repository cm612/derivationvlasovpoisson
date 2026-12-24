module
public import ChaosF.Section5.Proofs.CoefDyadicCap
public import ChaosF.Section4.Proofs.PointwiseDuhamel
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section5.MidDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open ChaosF.S5
open scoped ENNReal

/-- Absolute full-core impulse with the mean part, over the whole
nominal past interval; it dominates either orientation and all
shortened steps. -/
noncomputable def coefAbsImpulse (E : Env) (N : ℕ) (Cf h b : ℝ) (z z' : Phase) : ℝ :=
  charge N*(∫ u in (b-h)..b,‖E.K N ((E.φ u b z).1-(E.φ u b z').1)‖)+2*Cf*charge N*h

theorem coef_abs_meas {E : Env} {T pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h) (hbp : b∈paddedWindow E.T pad)
    (hsp : b-h∈paddedWindow E.T pad) :
    Measurable (Function.uncurry (coefAbsImpulse E N Cf h b)) := by
  let c := b-h
  let cl := fun u=>max c (min u b)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclW (u : ℝ) : cl u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out hsp hbp ⟨le_max_left _ _,max_le (by unfold c; linarith) (min_le_right _ _)⟩
  have hJ : Continuous (fun p : (Phase×Phase)×ℝ=>E.φ (cl p.2) b p.1.1) :=
    hE.flow.joint_continuous.comp_continuous
      ((hcl.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst.fst))
      (fun p=>⟨hclW _,hbp,mem_univ _⟩)
  have hJ' : Continuous (fun p : (Phase×Phase)×ℝ=>E.φ (cl p.2) b p.1.2) :=
    hE.flow.joint_continuous.comp_continuous
      ((hcl.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst.snd))
      (fun p=>⟨hclW _,hbp,mem_univ _⟩)
  have hK := pointwise_core_cont hE.cut hε
  let F := fun p : (Phase×Phase)×ℝ=>‖E.K N ((E.φ (cl p.2) b p.1.1).1-(E.φ (cl p.2) b p.1.2).1)‖
  have hF : Measurable F := (hK.comp (hJ.fst.sub hJ'.fst)).norm.measurable
  have hI : Measurable (fun p : Phase×Phase=>∫ u in Ioc c b,F (p,u)) := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hM : Measurable (fun p : Phase×Phase=>charge N*(∫ u in Ioc c b,F (p,u))+2*Cf*charge N*h) :=
    (measurable_const.mul hI).add measurable_const
  have he : Function.uncurry (coefAbsImpulse E N Cf h b)=(fun p : Phase×Phase=>charge N*(∫ u in Ioc c b,F (p,u))+2*Cf*charge N*h) := by
    funext p
    unfold coefAbsImpulse Function.uncurry
    dsimp only
    rw [intervalIntegral.integral_of_le (by linarith : b-h≤b)]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    unfold F cl c
    dsimp only
    rw [min_eq_left hu.2,max_eq_right hu.1.le]
  rw [he]
  exact hM

theorem coef_abs_symm (E : Env) (N : ℕ) (Cf h b : ℝ) (z z' : Phase) :
    coefAbsImpulse E N Cf h b z z'=coefAbsImpulse E N Cf h b z' z := by
  unfold coefAbsImpulse
  congr 2
  apply intervalIntegral.integral_congr
  intro u _
  change ‖coreForce E.ζ (E.ε N) ((E.φ u b z).1-(E.φ u b z').1)‖=‖coreForce E.ζ (E.ε N) ((E.φ u b z').1-(E.φ u b z).1)‖
  rw [show (E.φ u b z').1-(E.φ u b z).1=-((E.φ u b z).1-(E.φ u b z').1) by abel,coreForce_neg,norm_neg]

set_option maxHeartbeats 650000 in
/-- Absolute impulse domination, with the original nominal h in
both position and velocity components. -/
theorem coef_abs_dominates {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h)
    (hε : 0<E.ε N) (hpad : I.h<pad) (back : Bool) (z z' : Phase) :
    ‖endImp I E back z z'‖≤coefAbsImpulse E N Cf I.h I.b z z' := by
  let F := fun u=>charge N • E.K N ((E.φ u I.b z).1-(E.φ u I.b z').1)-
    ((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1
  have hc : I.b-I.h∈paddedWindow E.T pad := by
    exact ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hW : Icc (I.b-I.h) I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out hc hb hu
  have hZc (w : Phase) : ContinuousOn (fun u=>E.φ u I.b w) (Icc (I.b-I.h) I.b) :=
    fun u hu=>(hE.flow.deriv I.b hb u (hW hu) w).continuousAt.continuousWithinAt
  have hK := pointwise_core_cont hE.cut hε
  have hKc : ContinuousOn (fun u=>‖E.K N ((E.φ u I.b z).1-(E.φ u I.b z').1)‖) (Icc (I.b-I.h) I.b) :=
    (hK.comp_continuousOn ((hZc z).fst.sub (hZc z').fst)).norm
  let k := fun u : ℝ=>max (I.b-I.h) (min u I.b)
  have hk : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hkw (u : ℝ) : k u∈Icc (I.b-I.h) I.b := ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have heq (u : ℝ) (hu : u∈Icc (I.b-I.h) I.b) : k u=u := by unfold k; rw [min_eq_left hu.2,max_eq_right hu.1]
  have hField := RepulsiveChaos.reference_clamped_field hE.data.toRepulsive k hk (fun u=>hW (hkw u))
  have hcfield : ContinuousOn (fun u=>ChaosF.E E.f u (E.φ u I.b z).1) (Icc (I.b-I.h) I.b) := by
    refine (hField.continuousOn.comp (continuous_id.continuousOn.prodMk (hZc z).fst) (mapsTo_univ _ _)).congr ?_
    intro u hu; simp only [Function.comp_apply,id_eq,heq u hu]
  have hcF : ContinuousOn F (Icc (I.b-I.h) I.b) :=
    ((show ContinuousOn (fun _ : ℝ=>charge N) (Icc (I.b-I.h) I.b) from continuousOn_const).smul
      (hK.comp_continuousOn ((hZc z).fst.sub (hZc z').fst))).sub
      ((show ContinuousOn (fun _ : ℝ=>((N:ℝ)-1)⁻¹) (Icc (I.b-I.h) I.b) from continuousOn_const).smul hcfield)
  have hsub : Icc I.a I.b⊆Icc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
  have hNreal : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hq : 0<charge N := by unfold charge; positivity
  have hq' : ((N:ℝ)-1)⁻¹≤2*charge N := by
    unfold charge
    have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
    rw [inv_eq_one_div,inv_eq_one_div]
    rw [show (2:ℝ)*(1/N)=2/N by ring]
    apply (div_le_div_iff₀ (sub_pos.mpr hNreal) (by positivity : 0<(N:ℝ))).2
    linarith
  have hFn (u : ℝ) (hu : u∈Icc (I.b-I.h) I.b) :
      ‖F u‖≤charge N*‖E.K N ((E.φ u I.b z).1-(E.φ u I.b z').1)‖+2*Cf*charge N := by
    have hfield : ‖ChaosF.E E.f u (E.φ u I.b z).1‖≤Cf := by
      have hh := hE.data.field_score_derivatives u (hW hu) (E.φ u I.b z) 0 (by omega)
      simpa only [norm_iteratedFDeriv_zero] using (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh)
    unfold F
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hq.le,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hNreal.le))]
    exact add_le_add_right ((mul_le_mul hq' hfield (norm_nonneg _) (by positivity)).trans_eq (by ring)) _
  have he := pointwise_impulse_norm I.a I.b I.h ht.order hh ht.length back F (hcF.mono hsub)
  change ‖impulseVec I.h (I.from' back) (I.to' back) F‖≤_
  refine he.trans ?_
  rw [intervalIntegral.integral_of_le ht.order]
  have hdom : Ioc I.a I.b⊆Ioc (I.b-I.h) I.b := fun u hu=>⟨(by linarith [ht.length,hu.1]),hu.2⟩
  calc
    _ ≤ ∫ u in Ioc (I.b-I.h) I.b,‖F u‖ := setIntegral_mono_set (hcF.norm.intervalIntegrable_of_Icc (by linarith : I.b-I.h≤I.b)).1
      (ae_of_all _ fun _=>norm_nonneg _) (Filter.Eventually.of_forall hdom)
    _ ≤ ∫ u in Ioc (I.b-I.h) I.b,charge N*‖E.K N ((E.φ u I.b z).1-(E.φ u I.b z').1)‖+2*Cf*charge N :=
      setIntegral_mono_on (hcF.norm.intervalIntegrable_of_Icc (by linarith : I.b-I.h≤I.b)).1
        (((hKc.const_mul _).add continuousOn_const).intervalIntegrable_of_Icc (by linarith : I.b-I.h≤I.b)).1 measurableSet_Ioc
        (fun u hu=>hFn u (Ioc_subset_Icc_self hu))
    _ = _ := by
      rw [←intervalIntegral.integral_of_le (by linarith : I.b-I.h≤I.b),intervalIntegral.integral_add
        ((hKc.const_mul _).intervalIntegrable_of_Icc (by linarith : I.b-I.h≤I.b)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
      unfold coefAbsImpulse
      ring

end ChaosF.Proofs
