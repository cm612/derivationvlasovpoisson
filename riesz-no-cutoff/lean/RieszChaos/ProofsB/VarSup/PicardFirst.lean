module

public import RieszChaos.ProofsB.VarSup.PicardField
public import RieszChaos.ProofsB.VarSup.PicardFlowJet

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open Set MeasureTheory CoulombCutoff Metric
open scoped ContDiff NNReal

set_option maxHeartbeats 150000 in
/-- On a sufficiently short common interval the inverse bracket
comparison is close to one, which closes an invariant weighted
Picard ball without a constant-dependent circular force bound. -/
theorem small_inverse_bracket {T R : ℝ} (hT : 0≤T) (hT1 : T≤1) (hR : 0≤R)
    (hRT : R*T≤1) (hsmall : T*(10+R)≤1/40)
    (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase)
    (hE : ∀ r∈Icc (-T) T,∀ x,‖E r x‖≤R) (hφ : IsTimeDepFlow (CoulombCutoff.vlasovField E) φ) :
    ∀ t∈Icc (-T) T,∀ z,japaneseBracket z≤(21/20:ℝ)*japaneseBracket (φ 0 t z) := by
  intro t ht z
  let y := φ 0 t z
  let γ := fun r=>φ r t z
  have h0 : (0:ℝ)∈Icc (-T) T := ⟨by linarith,hT⟩
  have hy : 1≤japaneseBracket y := (le_max_left _ _).trans (jb_norm_comparison y).1
  have hy' : ‖y‖≤japaneseBracket y := (le_max_right _ _).trans (jb_norm_comparison y).1
  have hRadius (u : ℝ) (hu : u∈Icc (-T) T) : ‖γ u‖≤10*japaneseBracket y := by
    have H := norm_le_vlasovRadius (γ:=γ) (g:=fun u=>E u (γ u).1)
      hT hR (fun u _=>hφ.deriv t z u) (fun u hu=>hE u hu _) h0 hu (le_rfl : ‖y‖≤‖y‖)
    refine H.trans ?_
    unfold vlasovRadius
    have h2 : T*‖y‖≤‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hT1
    have h3 : T*(T*R)≤1 := (mul_le_of_le_one_left (mul_nonneg hT hR) hT1).trans (by simpa only [mul_comm] using hRT)
    nlinarith [h2,h3]
  have hdisp := norm_sub_le_of_vlasov (γ:=γ) (g:=fun u=>E u (γ u).1)
    hR (by positivity : 0≤10*japaneseBracket y) (fun u _=>hφ.deriv t z u)
    (fun u hu=>hE u hu _) hRadius h0 ht
  have hdisp' : ‖z-y‖≤(10*japaneseBracket y+R)*|t| := by
    dsimp [γ] at hdisp
    rw [hφ.self,sub_zero] at hdisp
    exact hdisp
  have hdelta : ‖japaneseBracket z-japaneseBracket y‖≤2*‖z-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>jb_smooth.differentiable (by simp) z)
      (fun z _=>jb_fderiv_bound z) (mem_univ _) (mem_univ _)
  have htime : |t|≤T := abs_le.mpr ht
  have hH : 0≤10*japaneseBracket y+R := by positivity
  have H := hdisp'.trans (mul_le_mul_of_nonneg_left htime hH)
  have hRj : R≤R*japaneseBracket y := le_mul_of_one_le_right hR hy
  have H' : ‖z-y‖≤(10+R)*T*japaneseBracket y := by
    nlinarith [mul_le_mul_of_nonneg_right hRj hT]
  rw [Real.norm_eq_abs] at hdelta
  have H'' := mul_le_mul_of_nonneg_right hsmall (japaneseBracket_pos y).le
  nlinarith [le_abs_self (japaneseBracket z-japaneseBracket y)]

set_option maxHeartbeats 150000 in
theorem small_inverse_weight {T R : ℝ} (hT : 0≤T) (hT1 : T≤1) (hR : 0≤R)
    (hRT : R*T≤1) (hsmall : T*(10+R)≤1/40)
    (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase)
    (hE : ∀ r∈Icc (-T) T,∀ x,‖E r x‖≤R) (hφ : IsTimeDepFlow (CoulombCutoff.vlasovField E) φ) :
    ∀ t∈Icc (-T) T,∀ z,PhaseWeight (φ 0 t z)≤2*PhaseWeight z := by
  intro t ht z
  have H := pow_le_pow_left₀ (japaneseBracket_pos z).le
    (small_inverse_bracket hT hT1 hR hRT hsmall E φ hE hφ t ht z) 10
  have H' : japaneseBracket z^10≤2*japaneseBracket (φ 0 t z)^10 :=
    (by simpa only [mul_pow] using H : japaneseBracket z^10≤(21/20:ℝ)^10*japaneseBracket (φ 0 t z)^10).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  unfold PhaseWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
    (pow_pos (japaneseBracket_pos _) _) (pow_pos (japaneseBracket_pos _) _),one_mul]
  exact H'

/-- A weighted C¹ Picard class, with time clamping but no derivatives
of the singular kernel in the definition. -/
structure FirstClass (T A B : ℝ) (f : ℝ→Phase→ℝ) : Prop where
  clamp : ∀ t,f t=f (clampLE T t)
  cont : Continuous (fun p : ℝ×Phase=>f p.1 p.2)
  diff : ∀ t,Differentiable ℝ (f t)
  jet_cont : Continuous (fun p : ℝ×Phase=>fderiv ℝ (f p.1) p.2)
  zero_bound : ∀ t z,‖f t z‖≤A*PhaseWeight z
  first_bound : ∀ t z,‖fderiv ℝ (f t) z‖≤B*PhaseWeight z

set_option maxHeartbeats 150000 in
/-- For a weighted C¹ density, the Riesz field is C¹ with time-continuous derivatives
and uniform amplitude and Lipschitz bounds for the fixed exponent. -/
theorem uncut_first_class_field {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ C : ℝ,0≤C ∧ ∀ T A B : ℝ,0≤A→0≤B→
      ∀ f : ℝ→Phase→ℝ,FirstClass T A B f →
      let E := rieszField α f
      Continuous (Function.uncurry E) ∧ (∀ t,Differentiable ℝ (E t)) ∧
      Continuous (fun p : ℝ×Pos=>fderiv ℝ (E p.1) p.2) ∧
      (∀ t x,‖E t x‖≤C*A) ∧ ∀ t x,‖fderiv ℝ (E t) x‖≤C*B := by
  obtain ⟨C,hC,H⟩ := uncut_phase_field hα 1
  refine ⟨C,hC,?_⟩
  intro T A B hA hB f hf
  let a := fun j : ℕ=>if j=0 then A else B
  have hreg (t : ℝ) : ContDiff ℝ 1 (f t) := contDiff_one_iff_fderiv.mpr
    ⟨hf.diff t,(hf.jet_cont.comp (continuous_const.prodMk continuous_id))⟩
  have hcont (j : ℕ) (hj : j≤1) : Continuous (fun p : ℝ×Phase=>iteratedFDeriv ℝ j (f p.1) p.2) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · exact ((continuousMultilinearCurryFin0 ℝ Phase ℝ).symm.continuous.comp hf.cont).congr
        (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp])
    · have he : j=1 := by omega
      subst j
      exact ((continuousMultilinearCurryRightEquiv' ℝ 0 Phase ℝ).symm.continuous.comp
        ((continuousMultilinearCurryFin0 ℝ Phase (Phase→L[ℝ]ℝ)).symm.continuous.comp hf.jet_cont)).congr
        (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp])
  have hbound (j : ℕ) (hj : j≤1) (t : ℝ) (z : Phase) :
      japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤a j := by
    have H' : ‖iteratedFDeriv ℝ j (f t) z‖≤a j*PhaseWeight z := by
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · simpa [a] using hf.zero_bound t z
      · have he : j=1 := by omega
        subst j
        simpa only [norm_iteratedFDeriv_one,a,show (1:ℕ)≠0 by omega,ite_false] using hf.first_bound t z
    unfold PhaseWeight at H'
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm] at H'
    exact H'
  obtain ⟨hc,hcc,hb⟩ := H f a hreg hcont
    (fun j _=>by by_cases he : j=0 <;> simp [a,he,hA,hB]) hbound
  refine ⟨?_,fun t=>(hc t).differentiable one_ne_zero,?_,?_,?_⟩
  · exact ((continuousMultilinearCurryFin0 ℝ Pos Pos).continuous.comp (hcc 0 (by norm_num))).congr
      (fun p=>by simp [Function.uncurry,iteratedFDeriv_zero_eq_comp])
  · have H' := (continuousMultilinearCurryRightEquiv' ℝ 0 Pos Pos).continuous.comp (hcc 1 le_rfl)
    exact ((continuousMultilinearCurryFin0 ℝ Pos (Pos→L[ℝ]Pos)).continuous.comp H').congr
      (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,
        LinearIsometryEquiv.apply_symm_apply,iteratedFDeriv_zero_eq_comp])
  · intro t x; simpa [a] using hb 0 (by norm_num) t x
  · intro t x; simpa [a,norm_iteratedFDeriv_one] using hb 1 le_rfl t x

set_option maxHeartbeats 150000 in
/-- One transport step of the weighted C¹ Picard ball, with
common force amplitude R and spatial derivative bound K.
The interval is chosen small once, not after the iteration rank. -/
theorem uncut_first_class_transport {T R K A B : ℝ}
    (hT : 0≤T) (hT1 : T≤1) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) (hB : 0≤B)
    (hRT : R*T≤1) (hsmall : T*(10+R)≤1/40) (hKT : (1+K)*T≤Real.log 2)
    (fin : Phase→ℝ) (hfin : ContDiff ℝ 1 fin)
    (hfin0 : ∀ z,‖fin z‖≤A*PhaseWeight z)
    (hfin1 : ∀ z,‖fderiv ℝ fin z‖≤B*PhaseWeight z)
    (E : ℝ→Pos→Pos)
    (hEc : Continuous (Function.uncurry E))
    (hEd : ∀ t,Differentiable ℝ (E t))
    (hED : Continuous (fun p : ℝ×Pos=>fderiv ℝ (E p.1) p.2))
    (hEb : ∀ t x,‖E t x‖≤R) (hKbound : ∀ t x,‖fderiv ℝ (E t) x‖≤K) :
    ∃ φ : ℝ→ℝ→Phase→Phase, IsTimeDepFlow (CoulombCutoff.vlasovField E) φ ∧
      (∀ s t,MeasurePreserving (φ s t) volume volume) ∧
      (Continuous (fun p : ℝ×ℝ×Phase=>φ p.1 p.2.1 p.2.2)) ∧
      FirstClass T (2*A) (4*B) (fun t z=>fin (φ 0 (clampLE T t) z)) := by
  let K' : NNReal := ⟨K,hK⟩
  let K'' : NNReal := ⟨1+K,by linarith⟩
  have hLip : ∀ t,LipschitzWith K' (E t) := fun t=>
    lipschitzWith_of_nnNorm_fderiv_le (hEd t) (fun x=>hKbound t x)
  have hFc : Continuous (Function.uncurry (CoulombCutoff.vlasovField E)) := by
    unfold Function.uncurry CoulombCutoff.vlasovField
    exact continuous_snd.snd.prodMk (hEc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFd (t : ℝ) : Differentiable ℝ (CoulombCutoff.vlasovField E t) := fun x=>
    (hasFDerivAt_vlasovField (hEd t x.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ×Phase=>fderiv ℝ (CoulombCutoff.vlasovField E p.1) p.2) := by
    have H : Continuous (fun p : ℝ×Phase=>vlasovLinConst+vlasovLinPart (fderiv ℝ (E p.1) p.2.1)) := by
      exact continuous_const.add (vlasovLinPart.continuous.comp (hED.comp (continuous_fst.prodMk continuous_snd.fst)))
    exact H.congr (fun p=>by rw [fderiv_vlasovField_eq (hEd p.1)])
  have hKb : ∀ t x,‖fderiv ℝ (CoulombCutoff.vlasovField E t) x‖≤K'' := fun t x=>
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
  have hΨw (t : ℝ) (z : Phase) : PhaseWeight (Ψ t z)≤2*PhaseWeight z :=
    small_inverse_weight hT hT1 hR hRT hsmall E φ (fun r _=>hEb r) hφ
      (clampLE T t) (abs_le.mp (abs_clampLE_le hT t).1) z
  refine ⟨φ,hφ,fun s t=>vlasovFlow_measurePreserving hEc hLip hφ s t,hφc,?_⟩
  change FirstClass T (2*A) (4*B) (fun t=>fin ∘ Ψ t)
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
      _ ≤ (B*(2*PhaseWeight z))*2 :=
        mul_le_mul ((hfin1 (Ψ t z)).trans (mul_le_mul_of_nonneg_left (hΨw t z) hB))
          (hΨbd t z) (norm_nonneg _) (by unfold PhaseWeight; positivity)
      _ = _ := by ring

set_option maxHeartbeats 150000 in
/-- Weighted initial-data difference for two nearby inverse maps.
The velocity integration can preserve the complete phase weight. -/
theorem weighted_inverse_difference (f : Phase→ℝ) (hf : Differentiable ℝ f)
    (A B δ : ℝ) (hA : 0≤A) (hB : 0≤B) (_hδ0 : 0≤δ) (hδ : δ≤1)
    (hb : ∀ z,‖fderiv ℝ f z‖≤A*PhaseWeight z)
    (φ ψ : Phase→Phase) (hφ : ∀ z,PhaseWeight (φ z)≤B*PhaseWeight z)
    (hnear : ∀ z,‖φ z-ψ z‖≤δ) :
    ∀ z,|f (φ z)-f (ψ z)|≤(A*3^10*B*δ)*PhaseWeight z := by
  intro z
  let x := φ z
  let y := ψ z
  have hy : y∈closedBall x 1 := by
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
    exact (hnear z).trans hδ
  have hder (u : Phase) (hu : u∈closedBall x 1) :
      ‖fderiv ℝ f u‖≤A*(3^10*PhaseWeight x) := by
    have H : ‖x-u‖≤1 := by simpa [mem_closedBall,dist_eq_norm,norm_sub_rev] using hu
    have hj : japaneseBracket x≤3*japaneseBracket u := by
      have hd : ‖japaneseBracket x-japaneseBracket u‖≤2*‖x-u‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _=>jb_smooth.differentiable (by simp) x)
          (fun x _=>jb_fderiv_bound x) (mem_univ _) (mem_univ _)
      rw [Real.norm_eq_abs] at hd
      have h1 : 1≤japaneseBracket u := (le_max_left _ _).trans (jb_norm_comparison u).1
      linarith [le_abs_self (japaneseBracket x-japaneseBracket u)]
    have hpow := pow_le_pow_left₀ (japaneseBracket_pos x).le hj 10
    have hwt : PhaseWeight u≤3^10*PhaseWeight x := by
      unfold PhaseWeight
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
        (pow_pos (japaneseBracket_pos u) _) (pow_pos (japaneseBracket_pos x) _),one_mul]
      simpa only [mul_pow] using hpow
    exact (hb u).trans (mul_le_mul_of_nonneg_left hwt hA)
  have H := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun u _=>hf u) hder (mem_closedBall_self zero_le_one) hy
  rw [Real.norm_eq_abs,abs_sub_comm (f y) (f x),norm_sub_rev y x] at H
  calc
    _≤A*(3^10*PhaseWeight x)*‖x-y‖ := H
    _≤A*(3^10*(B*PhaseWeight z))*δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ z) (by norm_num)) hA)
        (hnear z) (norm_nonneg _) (by unfold PhaseWeight; positivity)
    _=_ := by ring

set_option maxHeartbeats 150000 in
/-- The force difference for two weighted densities is bounded in the supremum norm
by their weighted difference. -/
theorem uncut_weighted_field_difference {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ C : ℝ,0≤C ∧
      ∀ (f g : Phase→ℝ) (A₁ A₂ δ : ℝ),0≤A₁→0≤A₂→0≤δ→
      Continuous f→Continuous g→
      (∀ z,‖f z‖≤A₁*PhaseWeight z)→(∀ z,‖g z‖≤A₂*PhaseWeight z)→
      (∀ z,‖f z-g z‖≤δ*PhaseWeight z)→
      ∀ x : Pos,‖rieszField α (fun _=>f) 0 x-
        rieszField α (fun _=>g) 0 x‖≤C*δ := by
  obtain ⟨K,hK,hKint⟩ := varSup_picard_weighted_kernel_integral hα
  let D := 256*(∫ v : Pos,PosWeight v)
  have hD : 0≤D := mul_nonneg (by norm_num) (integral_nonneg pos_weight_nonneg)
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  intro f g A₁ A₂ δ hA₁ hA₂ hδ hf hg hfB hgB hdiff x
  have hKmeas := varSup_picard_kernel_measurable α
  let marg := fun (h : Phase→ℝ) (x : Pos)=>∫ v : Pos,h (x,v)
  have hs (h : Phase→ℝ) (A : ℝ) (hA : 0≤A) (hc : Continuous h)
      (hb : ∀ z,‖h z‖≤A*PhaseWeight z) (x : Pos) :
      Integrable (fun v : Pos=>h (x,v)) ∧ ‖marg h x‖≤D*A*PosWeight x := by
    have H (v : Pos) : ‖h (x,v)‖≤256*A*PosWeight x*PosWeight v := by
      exact (hb (x,v)).trans ((mul_le_mul_of_nonneg_left (phase_weight_product x v) hA).trans_eq (by ring))
    have hi : Integrable (fun v : Pos=>h (x,v)) := (pos_weight_integrable.const_mul _).mono'
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ H)
    refine ⟨hi,?_⟩
    calc
      _≤∫ v : Pos,‖h (x,v)‖ := norm_integral_le_integral_norm _
      _≤∫ v : Pos,256*A*PosWeight x*PosWeight v :=
        integral_mono hi.norm (pos_weight_integrable.const_mul _) H
      _=_ := by rw [integral_const_mul]; unfold D; ring
  have hfM := hs f A₁ hA₁ hf hfB
  have hgM := hs g A₂ hA₂ hg hgB
  have hsubM := hs (fun z=>f z-g z) δ hδ (hf.sub hg) hdiff
  have hMdiff (y : Pos) : ‖marg f y-marg g y‖≤D*δ*PosWeight y := by
    rw [←integral_sub (hfM y).1 (hgM y).1]
    exact (hsubM y).2
  have hmeas (h : Phase→ℝ) (hc : Continuous h) : Measurable (marg h) :=
    ((hc.measurable.stronglyMeasurable).integral_prod_right' (ν:=volume)).measurable
  have hi (h : Phase→ℝ) (A : ℝ) (hA : 0≤A) (hc : Continuous h)
      (hm : ∀ y,‖marg h y‖≤D*A*PosWeight y) :
      Integrable (fun y : Pos=>marg h (x-y) • rieszKernel α y) := by
    apply ((hKint x).1.const_mul (D*A)).mono'
      (((hmeas h hc).comp (continuous_const.sub continuous_id).measurable).smul hKmeas).aestronglyMeasurable
    exact ae_of_all _ fun y=>by
      change ‖marg h (x-y) • rieszKernel α y‖ ≤ _
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hm (x-y)) (norm_nonneg _)).trans_eq (by unfold PosWeight; ring)
  have hfi := hi f A₁ hA₁ hf (fun y=>(hfM y).2)
  have hgi := hi g A₂ hA₂ hg (fun y=>(hgM y).2)
  have he (h : Phase→ℝ) : rieszField α (fun _=>h) 0 x=
      ∫ y : Pos,marg h (x-y) • rieszKernel α y := by
    unfold rieszField RieszChaos.spatialDensity marg
    rw [←integral_sub_left_eq_self (fun y : Pos=>(∫ v : Pos,h (y,v)) • rieszKernel α (x-y)) volume x]
    simp only [sub_sub_cancel]
  rw [he,he,←integral_sub hfi hgi]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫ y : Pos,(D*δ)*(‖rieszKernel α y‖*PosWeight (x-y)) := by
      apply integral_mono (hfi.sub hgi).norm ((hKint x).1.const_mul _)
      intro y
      change ‖marg f (x-y) • rieszKernel α y-marg g (x-y) • rieszKernel α y‖≤_
      rw [←sub_smul,norm_smul]
      exact (mul_le_mul_of_nonneg_right (hMdiff (x-y)) (norm_nonneg _)).trans_eq (by unfold PosWeight; ring)
    _=(D*δ)*(∫ y : Pos,‖rieszKernel α y‖*PosWeight (x-y)) := integral_const_mul _ _
    _≤_ := (mul_le_mul_of_nonneg_left (hKint x).2 (mul_nonneg hD hδ)).trans_eq (by ring)

end RieszChaos.ProofsB.VarSupPicard
