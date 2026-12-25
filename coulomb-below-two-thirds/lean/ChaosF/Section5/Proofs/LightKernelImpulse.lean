module
public import ChaosF.Section5.Proofs.LightNearKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Uncentred reference-pair impulse for an arbitrary continuous kernel. -/
noncomputable def lightKernelImpulse {N : ℕ} (K : Pos→Pos) (E : Env) (I : Step N)
    (back : Bool) (z z' : Phase) : Phase :=
  impulseVec I.h (I.from' back) (I.to' back)
    (fun u=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b z').1))

theorem light_kernel_impulse_meas {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (K : Pos→Pos) (hK : Continuous K) (back : Bool) :
    Measurable (Function.uncurry (lightKernelImpulse K E I back)) := by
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
  let F := fun p : (Phase×Phase)×ℝ=>charge N • K ((E.φ (cl p.2) I.b p.1.1).1-(E.φ (cl p.2) I.b p.1.2).1)
  have hF : Continuous F := (show Continuous (fun _ : (Phase×Phase)×ℝ=>charge N) from continuous_const).smul (hK.comp (hJ.fst.sub hJ'.fst))
  let G := fun p : (Phase×Phase)×ℝ=>((I.to' back-p.2)/I.h) • F p
  have hG : Measurable G := ((continuous_const.sub continuous_snd).div_const _ |>.smul hF).measurable
  have hFm : Measurable (fun p : Phase×Phase=>∫ u in Ioc I.a I.b,F (p,u)) := hF.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hGm : Measurable (fun p : Phase×Phase=>∫ u in Ioc I.a I.b,G (p,u)) := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (p : Phase×Phase) :
      Function.uncurry (lightKernelImpulse K E I back) p=
        if back then -(∫ u in Ioc I.a I.b,G (p,u),∫ u in Ioc I.a I.b,F (p,u)) else
          (∫ u in Ioc I.a I.b,G (p,u),∫ u in Ioc I.a I.b,F (p,u)) := by
    have hE (u : ℝ) (hu : u∈Ioc I.a I.b) : cl u=u := by unfold cl; rw [min_eq_left hu.2,max_eq_right hu.1.le]
    unfold lightKernelImpulse Function.uncurry impulseVec
    cases back <;> simp only [Step.from',Step.to',Bool.false_eq_true,if_false,if_true]
    · rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
      congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu <;> simp [F,G,hE u hu,Step.to']
    · rw [intervalIntegral.integral_symm I.a I.b,intervalIntegral.integral_symm I.a I.b]
      rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
      congr 1 <;> congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu <;> simp [F,G,hE u hu,Step.to']
  have he : Function.uncurry (lightKernelImpulse K E I back)=_ := funext hEq
  rw [he]
  cases back <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact hGm.prodMk hFm
  · exact (hGm.prodMk hFm).neg


/-- Kernel cap integrated over the actual (possibly shortened)
step, in either orientation. -/
theorem light_kernel_impulse_cap {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h) (hpad : I.h<pad)
    (K : Pos→Pos) (hK : Continuous K) (b : ℝ) (hb : 0≤b) (hcap : ∀ x,‖K x‖≤b)
    (back : Bool) (z z' : Phase) :
    ‖lightKernelImpulse K E I back z z'‖≤charge N*I.h*b := by
  have hq : 0≤charge N := by unfold charge; positivity
  let F := fun u=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b z').1)
  have hF : ContinuousOn F (Icc I.a I.b) := by
    have hsub : Icc I.a I.b⊆Icc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
    -- coef_class_cont includes the reference mean; use continuity of the path directly.
    have hbW : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
    have haW : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
    have hW : Icc I.a I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out haW hbW hu
    have hX (w : Phase) : ContinuousOn (fun u=>(E.φ u I.b w).1) (Icc I.a I.b) :=
      (fun u hu=>((hE.flow.deriv I.b hbW u (hW hu) w).continuousAt.fst).continuousWithinAt)
    exact ((hK.comp_continuousOn ((hX z).sub (hX z'))).const_smul (charge N))
  have h := pointwise_impulse_norm I.a I.b I.h ht.order hh ht.length back F hF
  change ‖lightKernelImpulse K E I back z z'‖≤_
  refine h.trans ?_
  calc
    _ ≤ ∫ _u in I.a..I.b,charge N*b := by
      apply intervalIntegral.integral_mono_on ht.order (hF.norm.intervalIntegrable_of_Icc ht.order) (continuous_const.intervalIntegrable _ _)
      intro u hu
      unfold F
      rw [norm_smul,Real.norm_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (hcap _) hq
    _ = (I.b-I.a)*(charge N*b) := by simp [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ht.length (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
