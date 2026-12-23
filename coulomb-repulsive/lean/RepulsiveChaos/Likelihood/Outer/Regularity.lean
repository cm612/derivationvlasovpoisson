module

public import RepulsiveChaos.Likelihood.Outer.A04
public import CoulombCutoff.Infra.Flow.JointC1

/-! A05: genuine reference spatial derivatives and smooth score; local
clamped fields agree with an arbitrary transported reference flow. -/

@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The spatial self-field is C¹ with a uniform half-Hölder derivative, hence
its derivative remains jointly continuous under any continuous time clamp. -/
theorem outer_clamped_regular {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (k : ℝ → ℝ) (hk : Continuous k)
    (hki : ∀ t, k t ∈ paddedWindow T pad) :
    (∀ t, Differentiable ℝ (E f (k t))) ∧
    Continuous (fun p : ℝ × Pos => fderiv ℝ (E f (k p.1)) p.2) ∧
    ∀ t x, ‖fderiv ℝ (E f (k t)) x‖ ≤ C := by
  obtain ⟨M,hM,hB⟩ := reference_spatial_bounds hf
  obtain ⟨K,hK,hconv⟩ := kernelConv_C1_holder (α := (1/2:ℝ)) (by norm_num) (by norm_num)
  let G : ℝ → Pos → Pos := fun t => E f (k t)
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) := reference_clamped_field hf k hk hki
  have hreg (t : ℝ) : ContDiff ℝ 1 (G t) ∧
      ∀ x y, ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K*(M+M+1)*‖x-y‖^(1/2:ℝ) := by
    have h := hB (k t) (hki t)
    have habs : ∀ x, |spatialDensity f (k t) x| ≤ M := fun x => by
      rw [abs_of_nonneg (h.1 x).1]; exact (h.1 x).2
    have hmass : (∫ x, |spatialDensity f (k t) x|) = 1 := by
      convert h.2.2.1 using 1
      congr 1
      funext x
      exact abs_of_nonneg (h.1 x).1
    have hH : ∀ x y, |spatialDensity f (k t) x-spatialDensity f (k t) y| ≤
        M*‖x-y‖^(1/2:ℝ) := by
      intro x y
      by_cases hr : ‖x-y‖ ≤ 1
      · exact (h.2.2.2 x y).trans (mul_le_mul_of_nonneg_left
          (Real.self_le_rpow_of_le_one (norm_nonneg _) hr (by norm_num)) hM)
      · have ha : |spatialDensity f (k t) x - spatialDensity f (k t) y| ≤ M := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [(h.1 x).1,(h.1 x).2,(h.1 y).1,(h.1 y).2]
        exact ha.trans (le_mul_of_one_le_right hM
          (Real.one_le_rpow (le_of_lt (lt_of_not_ge hr)) (by norm_num)))
    have hh := hconv 1 _ M M h.2.1 habs hH
    rw [hmass,abs_one,mul_one] at hh
    unfold G E
    rw [selfField_eq_kernelConv]
    exact ⟨hh.1,hh.2.2⟩
  have hd (t : ℝ) : Differentiable ℝ (G t) := (hreg t).1.differentiable one_ne_zero
  have hjoint : Continuous (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    have h := continuousOn_fderiv_of_holder (G:=G) (a:=p.1-1) (b:=p.1+1)
      (H:=K*(M+M+1)) (γ:=(1/2:ℝ)) (by norm_num) hGc.continuousOn
      (fun t _ => hd t) (fun t _ => (hreg t).2)
    have hnh : (Icc (p.1-1) (p.1+1) ×ˢ (univ : Set Pos)) ∈ 𝓝 p := by
      exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
    exact (h _ (mem_of_mem_nhds hnh)).continuousAt hnh
  refine ⟨hd,hjoint,?_⟩
  intro t x
  have hb := hf.field_score_derivatives (k t) (hki t) (x,0) 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hb
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb

/-- A global frozen extension of the reference characteristics on any closed
subwindow. Unlike the basic construction, the field has the regularity for
the spatial variation equation. -/
theorem outer_reference_extension {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a < b) :
    ∃ G : ℝ → Pos → Pos, ∃ ψ : ℝ → ℝ → Phase → Phase,
      Continuous (Function.uncurry (vlasovField G)) ∧
      (∀ t, Differentiable ℝ (vlasovField G t)) ∧
      Continuous (fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2) ∧
      (∀ t z, ‖fderiv ℝ (vlasovField G t) z‖ ≤ (1+C)) ∧
      IsTimeDepFlow (vlasovField G) ψ ∧
      (∀ r ∈ Ioo a b, ∀ t ∈ Ioo a b, φ r t = ψ r t) := by
  let k : ℝ → ℝ := fun t => max a (min b t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hki : ∀ t, k t ∈ paddedWindow T pad := fun t =>
    ⟨ha.1.trans_le (le_max_left _ _), (max_le hab.le (min_le_left _ _)).trans_lt hb.2⟩
  have hke : ∀ t ∈ Ioo a b, k t = t := fun t ht => by
    dsimp [k]; rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
  have hI : Ioo a b ⊆ paddedWindow T pad := fun _ hu =>
    ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  let G : ℝ → Pos → Pos := fun t => E f (k t)
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) := reference_clamped_field hf k hk hki
  obtain ⟨hd,hDF,hdb⟩ := outer_clamped_regular hf k hk hki
  have hGL : ∀ t, LipschitzWith (⟨C,hf.C_pos.le⟩ : NNReal) (G t) :=
    fun t => reference_field_lip hf (k t) (hki t)
  obtain ⟨hFc,hFd,hFDF,hFb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hd hDF hdb
  have hFL := lipschitzWith_vlasovField hGL
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  refine ⟨G,ψ,hFc,hFd,hFDF,hFb,hψ,?_⟩
  intro r hr t ht
  funext z
  exact ODE_solution_unique_of_mem_Ioo
    (K := max 1 (⟨C,hf.C_pos.le⟩:NNReal)) (v := vlasovField G) (s := fun _ => univ)
    (fun u _ => (hFL u).lipschitzOnWith) ht
    (fun u hu => ⟨by
      simpa [vlasovField,G,hke u hu] using hφ.deriv t (hI ht) u (hI hu) z,mem_univ _⟩)
    (fun u _ => ⟨hψ.deriv t z u,mem_univ _⟩)
    (by rw [hφ.self t (hI ht),hψ.self]) hr

/-- Smoothness of the full score in time and phase, obtained from the
jointly smooth positive reference density rather than from a bound on fderiv. -/
theorem outer_score_smooth {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ContDiffOn ℝ 3 (fun p : ℝ × Phase => score f p.1 p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  let S := paddedWindow T pad ×ˢ (univ : Set Phase)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let F : ℝ × Phase → ℝ := fun p => Real.log (f p.1 p.2)
  have hF : ContDiffOn ℝ 4 F S := hf.smooth.log (fun p hp => (hf.positive _ hp.1 _).ne')
  let L : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  have hD : ContDiffOn ℝ 3 (fderiv ℝ F) S := hF.fderiv_of_isOpen hS (by norm_num)
  let W : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Pos (ℝ × Phase) ℝ).flip L
  have hW : ContDiffOn ℝ 3 (fun p => -(InnerProductSpace.toDual ℝ Pos).symm (W (fderiv ℝ F p))) S :=
    ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (W.contDiff.comp_contDiffOn hD)).neg
  refine hW.congr ?_
  rintro ⟨t,x,v⟩ hp
  have hd : HasFDerivAt F (fderiv ℝ F (t,x,v)) (t,x,v) :=
    ((hF.contDiffAt (hS.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hin : HasFDerivAt (fun w : Pos => (t,x,w)) L v :=
    (hasFDerivAt_prodMk_right t (x,v)).comp v (hasFDerivAt_prodMk_right x v)
  have he := (hd.comp v hin).fderiv
  change score f t (x,v) = -(InnerProductSpace.toDual ℝ Pos).symm (W (fderiv ℝ F (t,x,v)))
  unfold score gradient
  rw [show fderiv ℝ (fun w : Pos => Real.log (f t (x,w))) v =
      (fderiv ℝ F (t,x,v)).comp L from he]
  rfl


/-- A jointly continuous field with continuous spatial derivative yields a
flow jointly C¹ in final time and initial position. -/
theorem outer_global_final_C1 {K : NNReal} {G : ℝ → Pos → Pos}
    (hFc : Continuous (Function.uncurry (vlasovField G)))
    (hFd : ∀ t, Differentiable ℝ (vlasovField G t))
    (hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (vlasovField G t) x‖ ≤ K)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField G) ψ) (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × Phase => ψ p.1 s p.2) := by
  let F := vlasovField G
  have hdiff (t : ℝ) : Differentiable ℝ (ψ t s) :=
    (flow_fderiv_continuous_bound hFc hFd hDF hK hψ t s).1
  have hD := continuous_fderiv_timedepFlow_final hFc hFd hDF hK hψ s
  have hFL : ∀ t, LipschitzWith K (F t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le (hFd t) fun x => by
      change ‖fderiv ℝ (F t) x‖ ≤ (K:ℝ)
      exact hK t x
  let f₁ : ℝ → Phase → ℝ →L[ℝ] Phase := fun t x =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (F t (ψ t s x))
  let f₂ : ℝ → Phase → Phase →L[ℝ] Phase := fun t x => fderiv ℝ (ψ t s) x
  have hc₁ : Continuous (Function.uncurry f₁) := by
    have h1 : Continuous (fun p : ℝ × Phase => F p.1 (ψ p.1 s p.2)) :=
      hFc.comp (continuous_fst.prodMk ((hψ.continuous_joint hFL).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ Phase 1).continuous.comp h1
  have hc₂ : Continuous (Function.uncurry f₂) := hD
  have hstrict (p : ℝ × Phase) : HasStrictFDerivAt (fun p : ℝ × Phase => ψ p.1 s p.2)
      ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p :=
    hasStrictFDerivAt_uncurry_coprod (f := fun t x => ψ t s x) (f₁ := f₁) (f₂ := f₂)
      (Eventually.of_forall fun v => (hψ.deriv s v.2 v.1).hasFDerivAt)
      (Eventually.of_forall fun v => (hdiff v.1 v.2).hasFDerivAt)
      hc₁.continuousAt hc₂.continuousAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hstrict p).hasFDerivAt.differentiableAt,?_⟩
  have he : fderiv ℝ (fun p : ℝ × Phase => ψ p.1 s p.2) =
      fun p => (f₁ p.1 p.2).coprod (f₂ p.1 p.2) :=
    funext fun p => (hstrict p).hasFDerivAt.fderiv
  rw [he]
  exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hc₁.prodMk hc₂)

/-- The full two-time flow is jointly C¹ by composing the fixed-base final
and initial flows. -/
theorem outer_global_joint_C1 {K : NNReal} {G : ℝ → Pos → Pos}
    (hFc : Continuous (Function.uncurry (vlasovField G)))
    (hFd : ∀ t, Differentiable ℝ (vlasovField G t))
    (hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (vlasovField G t) x‖ ≤ K)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField G) ψ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2) := by
  have hFL : ∀ t, LipschitzWith K (vlasovField G t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le (hFd t) fun x => by
      change ‖fderiv ℝ (vlasovField G t) x‖ ≤ (K:ℝ)
      exact hK t x
  have hfinal := outer_global_final_C1 hFc hFd hDF hK hψ 0
  have hinit := (hasFDerivAt_timedepFlow_initial hFc hFd hDF hK hψ 0).1
  have hcomp : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 0 (ψ 0 p.2.1 p.2.2)) :=
    hfinal.comp (contDiff_fst.prodMk (hinit.comp contDiff_snd))
  convert hcomp using 1
  funext p
  exact timedepFlow_comp hFc hFL hψ p.1 0 p.2.1 p.2.2

/-- The velocity derivative of position gains a time factor. This follows
directly from the full flow Lipschitz estimate by integrating the velocity
difference with identical initial positions. -/
theorem outer_global_velocity_derivatives {K : NNReal} {G : ℝ → Pos → Pos}
    (hFc : Continuous (Function.uncurry (vlasovField G)))
    (hFd : ∀ t, Differentiable ℝ (vlasovField G t))
    (hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (vlasovField G t) x‖ ≤ K)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField G) ψ)
    {s r : ℝ} (hsr : s ≤ r) (x v : Pos) :
    ‖fderiv ℝ (fun w : Pos => ψ r s (x,w)) v‖ ≤ Real.exp (K*(r-s)) ∧
      ‖fderiv ℝ (fun w : Pos => (ψ r s (x,w)).1) v‖ ≤ (r-s)*Real.exp (K*(r-s)) := by
  have hFL : ∀ t, LipschitzWith K (vlasovField G t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le (hFd t) fun x => by
      change ‖fderiv ℝ (vlasovField G t) x‖ ≤ (K:ℝ)
      exact hK t x
  let L := Real.exp ((K:ℝ)*(r-s))
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hphase (u : ℝ) (hu : u ∈ Icc s r) (w w' : Pos) :
      ‖ψ u s (x,w)-ψ u s (x,w')‖ ≤ L*‖w-w'‖ := by
    have h := timedepFlow_lipschitz_in_initial hFL hψ u s (x,w) (x,w')
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at h
    refine h.trans ?_
    rw [show ‖(x,w)-(x,w')‖ = ‖w-w'‖ by simp [Prod.norm_def,Prod.sub_def]]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s) K.2)) (norm_nonneg (w-w'))
  have hpLip : LipschitzWith (⟨L,hL⟩:NNReal) (fun w : Pos => ψ r s (x,w)) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hphase r ⟨hsr,le_rfl⟩ w w'
  have hpos (w w' : Pos) : ‖(ψ r s (x,w)).1-(ψ r s (x,w')).1‖ ≤ (r-s)*L*‖w-w'‖ := by
    let h := fun u : ℝ => (ψ u s (x,w)).1-(ψ u s (x,w')).1
    have hd (u : ℝ) : HasDerivAt h ((ψ u s (x,w)).2-(ψ u s (x,w')).2) u := by
      exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (hψ.deriv s (x,w) u)).sub ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (hψ.deriv s (x,w') u))
    have h0 : h s = 0 := by simp [h,hψ.self]
    have H := Convex.norm_image_sub_le_of_norm_deriv_le (f := h) (C := L*‖w-w'‖)
      (fun u _ => (hd u).differentiableAt)
      (fun u hu => by
        rw [(hd u).deriv]
        exact (norm_snd_le (ψ u s (x,w)-ψ u s (x,w'))).trans (hphase u hu w w'))
      (convex_Icc s r) (show s ∈ Icc s r from ⟨le_rfl,hsr⟩) (show r ∈ Icc s r from ⟨hsr,le_rfl⟩)
    rw [h0,sub_zero,Real.norm_of_nonneg (sub_nonneg.mpr hsr)] at H
    calc _ ≤ L*‖w-w'‖*(r-s) := H
      _ = _ := by ring
  have hxLip : LipschitzWith (⟨(r-s)*L,mul_nonneg (sub_nonneg.mpr hsr) hL⟩:NNReal)
      (fun w : Pos => (ψ r s (x,w)).1) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hpos w w'
  exact ⟨norm_fderiv_le_of_lipschitz ℝ hpLip,norm_fderiv_le_of_lipschitz ℝ hxLip⟩

end RepulsiveChaos
