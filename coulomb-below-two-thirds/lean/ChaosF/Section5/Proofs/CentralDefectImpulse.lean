module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightKernelImpulse

@[expose] public section
namespace ChaosF.Proofs
open S5 Set MeasureTheory Classical

theorem central_end_impulse_meas {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (hε : 0<E.ε N) (back : Bool) :
    Measurable (Function.uncurry (endImp I E back)) := by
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
  have hK := pointwise_core_cont hE.cut hε
  have hfield := dns_reference_clamped_field hE.data cl hcl hclW
  let F := fun p : (Phase×Phase)×ℝ=>charge N • E.K N ((E.φ (cl p.2) I.b p.1.1).1-(E.φ (cl p.2) I.b p.1.2).1)-
      ((N:ℝ)-1)⁻¹ • ChaosF.E E.f (cl p.2) (E.φ (cl p.2) I.b p.1.1).1
  have hField : Continuous (fun p : (Phase×Phase)×ℝ=>ChaosF.E E.f (cl p.2) (E.φ (cl p.2) I.b p.1.1).1) :=
    hfield.comp (continuous_snd.prodMk hJ.fst)
  have hF : Continuous F := ((show Continuous (fun _ : (Phase×Phase)×ℝ=>charge N) from continuous_const).smul
    (hK.comp (hJ.fst.sub hJ'.fst))).sub ((show Continuous (fun _ : (Phase×Phase)×ℝ=>((N:ℝ)-1)⁻¹) from continuous_const).smul hField)
  let G := fun p : (Phase×Phase)×ℝ=>((I.to' back-p.2)/I.h) • F p
  have hG : Measurable G := ((continuous_const.sub continuous_snd).div_const _ |>.smul hF).measurable
  have hFm : Measurable (fun p : Phase×Phase=>∫ u in Ioc I.a I.b,F (p,u)) := hF.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hGm : Measurable (fun p : Phase×Phase=>∫ u in Ioc I.a I.b,G (p,u)) := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (p : Phase×Phase) :
      Function.uncurry (endImp I E back) p=
        if back then -(∫ u in Ioc I.a I.b,G (p,u),∫ u in Ioc I.a I.b,F (p,u)) else
          (∫ u in Ioc I.a I.b,G (p,u),∫ u in Ioc I.a I.b,F (p,u)) := by
    have hE (u : ℝ) (hu : u∈Ioc I.a I.b) : cl u=u := by unfold cl; rw [min_eq_left hu.2,max_eq_right hu.1.le]
    unfold endImp Function.uncurry impulseVec
    cases back <;> simp only [Step.from',Step.to',Bool.false_eq_true,if_false,if_true]
    · rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
      congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu <;> simp [F,G,hE u hu,Step.to']
    · rw [intervalIntegral.integral_symm I.a I.b,intervalIntegral.integral_symm I.a I.b]
      rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
      congr 1 <;> congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu <;> simp [F,G,hE u hu,Step.to']
  have he : Function.uncurry (endImp I E back)=_ := funext hEq
  rw [he]
  cases back <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact hGm.prodMk hFm
  · exact (hGm.prodMk hFm).neg


noncomputable def centralImpulse {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (x z : Phase) : Phase := M x (endImp I E back x z)

theorem central_impulse_meas {E : Env} {pad Cf cf CM : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hε : 0<E.ε N) (back : Bool)
    (M : Phase→Phase→Phase) (hM : IsRecv CM M) :
    Measurable (Function.uncurry (centralImpulse I E back M)) := by
  have hm := central_end_impulse_meas hE I ht hε back
  have ht : Measurable (fun p : Phase×Phase=>(p.1,endImp I E back p.1 p.2)) := measurable_fst.prodMk hm
  exact hM.meas.comp ht

end ChaosF.Proofs
