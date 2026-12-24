module
public import ChaosF.Section5.Proofs.LightPath
public import ChaosF.Section5.Proofs.CoefClassDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Full near impulse at radius h, without the mean term. -/
noncomputable def lightNearRaw {N : ℕ} (χ : ℝ→ℝ) (E : Env) (I : Step N) (back : Bool)
    (z z' : Phase) : Phase :=
  impulseVec I.h (I.from' back) (I.to' back)
    (fun u=>charge N • radialForce χ (E.K N) I.h ((E.φ u I.b z).1-(E.φ u I.b z').1))

noncomputable def lightClip (s : ℝ) (v : Phase) : Phase := if ‖v‖ ≤ s then v else (s/‖v‖) • v

/-- The clipping map is measurable, does not increase norms, and
its difference from the identity costs at most norm²/s. -/
theorem light_clip_facts (s : ℝ) (hs : 0 < s) :
    Measurable (lightClip s) ∧
      (∀ v : Phase,‖lightClip s v‖ ≤ s ∧ ‖lightClip s v‖ ≤ ‖v‖ ∧ ‖v-lightClip s v‖ ≤ ‖v‖^2/s) := by
  refine ⟨measurable_id.piecewise (measurableSet_le continuous_norm.measurable measurable_const)
    ((measurable_const.div continuous_norm.measurable).smul measurable_id),?_⟩
  intro v
  by_cases hv : ‖v‖ ≤ s
  · rw [show lightClip s v=v by simp [lightClip,hv]]
    simp [hv,div_nonneg (sq_nonneg _) hs.le]
  · have hv' := not_le.mp hv
    have hv0 := hs.trans hv'
    have hclip : ‖lightClip s v‖=s := by
      rw [lightClip,if_neg hv,norm_smul,Real.norm_of_nonneg (div_nonneg hs.le hv0.le)]
      field_simp
    refine ⟨hclip.le,hclip.trans_le hv'.le,?_⟩
    unfold lightClip
    have heq : v-(s/‖v‖) • v=(1-s/‖v‖) • v := by rw [sub_smul,one_smul]
    rw [if_neg hv,heq,norm_smul,Real.norm_of_nonneg
      (sub_nonneg.mpr ((div_le_one hv0).2 hv'.le))]
    apply (le_div_iff₀ hs).2
    have he : (1-s/‖v‖)*‖v‖=‖v‖-s := by field_simp
    rw [he]
    nlinarith [sq_nonneg (‖v‖-s)]

/-- Measurability of the near impulse for the actual terminal
marks, obtained by clamping time for the joint integral. -/
theorem light_near_raw_meas {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (hε : 0 < E.ε N) (back : Bool) :
    Measurable (Function.uncurry (lightNearRaw χ E I back)) := by
  let cl := fun u=>max I.a (min u I.b)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hclW (u : ℝ) : cl u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out ha hb ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hJ : Continuous (fun p : (Phase×Phase)×ℝ=>E.φ (cl p.2) I.b p.1.1) :=
    hE.flow.joint_continuous.comp_continuous
      ((hcl.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst.fst))
      (fun p=>⟨hclW _,hb,mem_univ _⟩)
  have hJ' : Continuous (fun p : (Phase×Phase)×ℝ=>E.φ (cl p.2) I.b p.1.2) :=
    hE.flow.joint_continuous.comp_continuous
      ((hcl.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst.snd))
      (fun p=>⟨hclW _,hb,mem_univ _⟩)
  have hK : Continuous (radialForce χ (E.K N) I.h) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)
  let F := fun p : (Phase×Phase)×ℝ=>charge N • radialForce χ (E.K N) I.h ((E.φ (cl p.2) I.b p.1.1).1-(E.φ (cl p.2) I.b p.1.2).1)
  have hF : Continuous F := (show Continuous (fun _ : (Phase×Phase)×ℝ=>charge N) from continuous_const).smul (hK.comp (hJ.fst.sub hJ'.fst))
  let G := fun p : (Phase×Phase)×ℝ=>((I.to' back-p.2)/I.h) • F p
  have hG : Measurable G := ((continuous_const.sub continuous_snd).div_const _ |>.smul hF).measurable
  have hFm : Measurable (fun p : Phase×Phase=>∫ u in Ioc I.a I.b,F (p,u)) := hF.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hGm : Measurable (fun p : Phase×Phase=>∫ u in Ioc I.a I.b,G (p,u)) := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (p : Phase×Phase) :
      Function.uncurry (lightNearRaw χ E I back) p=
        if back then -(∫ u in Ioc I.a I.b,G (p,u),∫ u in Ioc I.a I.b,F (p,u)) else
          (∫ u in Ioc I.a I.b,G (p,u),∫ u in Ioc I.a I.b,F (p,u)) := by
    have hE (u : ℝ) (hu : u∈Ioc I.a I.b) : cl u=u := by unfold cl; rw [min_eq_left hu.2,max_eq_right hu.1.le]
    unfold lightNearRaw Function.uncurry impulseVec
    cases back <;> simp only [Step.from',Step.to',Bool.false_eq_true,if_false,if_true]
    · rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
      congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu <;> simp [F,G,hE u hu,Step.to']
    · rw [intervalIntegral.integral_symm I.a I.b,intervalIntegral.integral_symm I.a I.b]
      rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
      congr 1 <;> congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu <;> simp [F,G,hE u hu,Step.to']
  have he : Function.uncurry (lightNearRaw χ E I back)=_ := funext hEq
  rw [he]
  cases back <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact hGm.prodMk hFm
  · exact (hGm.prodMk hFm).neg

/-- The slow-source clipped near vector is measurable even when
the receiving linear map is only measurable in its first mark. -/
noncomputable def lightNearClipped {N : ℕ} (χ : ℝ→ℝ) (E : Env) (I : Step N) (back : Bool)
    (M : Phase→Phase→Phase) (z z' : Phase) : Phase :=
  if ‖z'.2‖ ≤ logScale N^2 then lightClip (2*tStar N) (M z (lightNearRaw χ E I back z z')) else 0

theorem light_near_clipped_meas {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hε : 0 < E.ε N)
    (hN : 2 ≤ N) (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) :
    Measurable (Function.uncurry (lightNearClipped χ E I back M)) := by
  have hR := light_near_raw_meas hχ hE I ht hε back
  have hts := (coef_large_scales N hN).1
  have hC := (light_clip_facts (2*tStar N) (by positivity)).1
  unfold lightNearClipped Function.uncurry
  exact (hC.comp (hM.meas.comp (measurable_fst.prodMk hR))).piecewise
    (measurableSet_le (measurable_snd.snd.norm) measurable_const) measurable_const

end ChaosF.Proofs
