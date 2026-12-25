module
public import RieszChaos.ProofsB.InfoData.VariantFirstClass
public import RieszChaos.ProofsB.InfoData.PerturbHigherFlowJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff NNReal

/-- One transport step of the weighted C¹ Picard ball, with
common force amplitude R and spatial derivative bound K.
The interval is chosen small once, not after the iteration rank. -/
theorem w1_variant_first_class_transport {T R K A B : ℝ}
    (hT : 0≤T) (hT1 : T≤1) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) (hB : 0≤B)
    (hRT : R*T≤1) (hsmall : T*(10+R)≤1/40) (hKT : (1+K)*T≤Real.log 2)
    (fin : Phase→ℝ) (hfin : ContDiff ℝ 1 fin)
    (hfin0 : ∀ z,‖fin z‖≤A*w1PhaseWeight z)
    (hfin1 : ∀ z,‖fderiv ℝ fin z‖≤B*w1PhaseWeight z)
    (E : ℝ→Pos→Pos)
    (hEc : Continuous (Function.uncurry E))
    (hEd : ∀ t,Differentiable ℝ (E t))
    (hED : Continuous (fun p : ℝ×Pos=>fderiv ℝ (E p.1) p.2))
    (hEb : ∀ t x,‖E t x‖≤R) (hKbound : ∀ t x,‖fderiv ℝ (E t) x‖≤K) :
    ∃ φ : ℝ→ℝ→Phase→Phase, IsTimeDepFlow (vlasovField E) φ ∧
      (∀ s t,MeasurePreserving (φ s t) volume volume) ∧
      (Continuous (fun p : ℝ×ℝ×Phase=>φ p.1 p.2.1 p.2.2)) ∧
      W1VariantFirstClass T (2*A) (4*B) (fun t z=>fin (φ 0 (clampLE T t) z)) := by
  let K' : NNReal := ⟨K,hK⟩
  let K'' : NNReal := ⟨1+K,by linarith⟩
  have hLip : ∀ t,LipschitzWith K' (E t) := fun t=>
    lipschitzWith_of_nnNorm_fderiv_le (hEd t) (fun x=>hKbound t x)
  have hFc : Continuous (Function.uncurry (vlasovField E)) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hEc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFd (t : ℝ) : Differentiable ℝ (vlasovField E t) := fun x=>
    (hasFDerivAt_vlasovField (hEd t x.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ×Phase=>fderiv ℝ (vlasovField E p.1) p.2) := by
    have H : Continuous (fun p : ℝ×Phase=>vlasovLinConst+vlasovLinPart (fderiv ℝ (E p.1) p.2.1)) := by
      exact continuous_const.add (vlasovLinPart.continuous.comp (hED.comp (continuous_fst.prodMk continuous_snd.fst)))
    exact H.congr (fun p=>by rw [fderiv_vlasovField_eq (hEd p.1)])
  have hKb : ∀ t x,‖fderiv ℝ (vlasovField E t) x‖≤K'' := fun t x=>
    (norm_fderiv_vlasovField_le (hEd t) x).trans (add_le_add le_rfl (hKbound t x.1))
  have hFL := lipschitzWith_vlasovField hLip
  obtain ⟨φ,hφ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  have hφc := hφ.continuous_joint hFL
  have hφD := flow_derivative_joint hFc hFd hDF hKb hφ
  let Ψ := fun t z=>φ 0 (clampLE T t) z
  have hΨc : Continuous (fun p : ℝ×Phase=>Ψ p.1 p.2) :=
    hφc.comp (continuous_const.prodMk (((continuous_clampLE T).comp continuous_fst).prodMk continuous_snd))
  have hΨD : Continuous (fun p : ℝ×Phase=>fderiv ℝ (Ψ p.1) p.2) :=
    hφD.comp (continuous_const.prodMk (((continuous_clampLE T).comp continuous_fst).prodMk continuous_snd))
  have hΨdiff (t : ℝ) : Differentiable ℝ (Ψ t) :=
    (flow_fderiv_continuous_bound hFc hFd hDF hKb hφ 0 (clampLE T t)).1
  have hΨbd (t : ℝ) (z : Phase) : ‖fderiv ℝ (Ψ t) z‖≤2 := by
    have H := (flow_fderiv_continuous_bound hFc hFd hDF hKb hφ 0 (clampLE T t)).2.2 z
    rw [zero_sub,abs_neg] at H
    refine H.trans ?_
    rw [←Real.exp_log (by norm_num : 0<(2:ℝ))]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (abs_clampLE_le hT t).1 (by linarith : 0≤1+K)).trans hKT)
  have hΨw (t : ℝ) (z : Phase) : w1PhaseWeight (Ψ t z)≤2*w1PhaseWeight z :=
    w1_small_inverse_weight hT hT1 hR hRT hsmall E φ (fun r _=>hEb r) hφ
      (clampLE T t) (abs_le.mp (abs_clampLE_le hT t).1) z
  refine ⟨φ,hφ,fun s t=>vlasovFlow_measurePreserving hEc hLip hφ s t,hφc,?_⟩
  change W1VariantFirstClass T (2*A) (4*B) (fun t=>fin ∘ Ψ t)
  have hfd := hfin.differentiable one_ne_zero
  have hfc := hfin.continuous_fderiv (by norm_num)
  constructor
  · intro t
    unfold Ψ
    rw [clampLE_clampLE]
  · exact hfin.continuous.comp hΨc
  · intro t
    exact hfd.comp (hΨdiff t)
  · have H := (hfc.comp hΨc).clm_comp hΨD
    exact H.congr (fun p=>fderiv_comp p.2 (hfd _) (hΨdiff p.1 p.2) |>.symm)
  · intro t z
    exact (hfin0 (Ψ t z)).trans ((mul_le_mul_of_nonneg_left (hΨw t z) hA).trans_eq (by ring))
  · intro t z
    rw [fderiv_comp z (hfd _) (hΨdiff t z)]
    calc
      _ ≤ ‖fderiv ℝ fin (Ψ t z)‖*‖fderiv ℝ (Ψ t) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (B*(2*w1PhaseWeight z))*2 :=
        mul_le_mul ((hfin1 (Ψ t z)).trans (mul_le_mul_of_nonneg_left (hΨw t z) hB))
          (hΨbd t z) (norm_nonneg _) (by unfold w1PhaseWeight; positivity)
      _ = _ := by ring

end RieszChaos.ProofsB
