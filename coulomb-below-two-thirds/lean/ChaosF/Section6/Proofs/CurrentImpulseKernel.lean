module
public import ChaosF.Section6.Proofs.CurrentTcurImpulse
public import ChaosF.Section6.Proofs.XvalMeasBase
public import ChaosF.Section2.Proofs.ExtKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7

/-- The clamped path has the same values as the physical Vlasov path on
the step. Defining it directly on a mark avoids conditioning on an
entire configuration. -/
noncomputable def currentMarkPath (F : Pred) {N : ℕ} (L : Restart N) (z : Phase) (t : ℝ) : Pos :=
  (F.E.φ (RepulsiveChaos.tpClamp F.E.T t) L.I.a z).1

noncomputable def currentImpulseKernel (F : Pred) {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (z : Phase) (t : ℝ) (w : Phase) : Pos :=
  charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L)
    (currentMarkPath F L z t-currentMarkPath F L w t)

noncomputable def currentCenteredImpulse (F : Pred) {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (μ : Measure Phase) (z w : Phase) (t : ℝ) : Pos :=
  ∫ u in L.I.a..t,currentImpulseKernel F L χ z u w - ∫ w',currentImpulseKernel F L χ z u w' ∂μ

theorem current_mark_path_cont {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) :
    Continuous (fun p : Phase×ℝ=>currentMarkPath F L p.1 p.2) := by
  have hp := hF.env.data.pad_pos
  have hwin (u : ℝ) (hu : u∈Icc 0 F.E.T) : u∈paddedWindow F.E.T pad := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hs : L.I.a∈paddedWindow F.E.T pad := hwin _ ⟨hF.ok.start.trans hF.mem.1,hF.mem.2.trans hF.ok.stop⟩
  have hmap : Continuous (fun p : Phase×ℝ=>(RepulsiveChaos.tpClamp F.E.T p.2,L.I.a,p.1)) :=
    ((RepulsiveChaos.tpClamp_continuous _).comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)
  exact (hF.env.flow.joint_continuous.comp_continuous hmap
    (fun p=>⟨hwin _ (RepulsiveChaos.tpClamp_mem hF.env.data.T_pos.le _),hs,mem_univ _⟩)).fst

theorem current_impulse_kernel_cont {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) :
    Continuous (fun p : (Phase×ℝ)×Phase=>currentImpulseKernel F L χ p.1.1 p.1.2 p.2) := by
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hout : Continuous (outForce χ F.E.ζ (F.E.ε N) (rCur L)) := by
    unfold outForce RepulsiveChaos.radialForce
    exact (pi_core_continuous hF.env.cut he).sub
      ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pi_core_continuous hF.env.cut he))
  have hp := current_mark_path_cont L P Bs T pad Cf cf hF
  exact (hout.comp ((hp.comp continuous_fst).sub (hp.comp (continuous_snd.prodMk continuous_fst.snd)))).const_smul (charge N)

theorem current_impulse_kernel_cap {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hr : 0<rCur L) (z w : Phase) (t : ℝ) :
    ‖currentImpulseKernel F L χ z t w‖≤charge N*(16/(rCur L)^2) := by
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hq : 0≤charge N := by unfold charge; positivity
  unfold currentImpulseKernel
  rw [norm_smul,Real.norm_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left (xt_out_le hχ hF.env.cut he hr _).2 hq

/-- Generic bounded prefix primitive with a measurable parameter. -/
theorem current_bounded_primitive {α : Type*} [MeasurableSpace α]
    (G : α×ℝ→Pos) (hG : Measurable G) (M a b h : ℝ) (hM : 0≤M)
    (hab : a≤b) (hlen : b-a≤h) (hcap : ∀ p,‖G p‖≤M) :
    (∀ t∈Icc a b,Measurable (fun z=>∫ u in a..t,G (z,u))) ∧
    (∀ z,ContinuousOn (fun t=>∫ u in a..t,G (z,u)) (Icc a b)) ∧
    ∀ z t,t∈Icc a b→‖∫ u in a..t,G (z,u)‖≤M*h := by
  refine ⟨fun t ht=>xv_integral_meas G hG a (fun _=>t) measurable_const (fun _=>ht.1),?_,?_⟩
  · intro z
    have hm : Measurable (fun t=>G (z,t)) := hG.comp (measurable_const.prodMk measurable_id)
    have hi : IntegrableOn (fun t=>G (z,t)) (Icc a b) := by
      letI : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun t=>hcap (z,t))
    rw [←uIcc_of_le hab] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  · intro z t ht
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun u=>G (z,u)) (a:=a) (b:=t) (C:=M) (fun u _=>hcap (z,u))
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at H
    exact H.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans hlen) hM)

/-- Center a bounded jointly measurable kernel, then integrate its
time prefix. Separating this step keeps the actual Vlasov definitions
out of the Bochner integral elaboration. -/
theorem current_centered_primitive_data {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α→ℝ→α→Pos) (M a b h : ℝ)
    (hM : 0≤M) (hab : a≤b) (hlen : b-a≤h)
    (hm : Measurable (fun p : (α×ℝ)×α=>g p.1.1 p.1.2 p.2))
    (hbound : ∀ z w t,‖g z t w‖≤M) :
    let I := Icc a b
    let v := fun z w t=>∫ u in a..t,g z u w-∫ y,g z u y ∂μ
    (∀ t∈I,Measurable (fun p : α×α=>v p.1 p.2 t)) ∧
    (∀ z w,ContinuousOn (v z w) I) ∧
    ∀ z w t,t∈I→‖v z w t‖≤2*M*h := by
  intro I v
  have hmean : Measurable (fun p : α×ℝ=>∫ w,g p.1 p.2 w ∂μ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  let G := fun p : (α×α)×ℝ=>g p.1.1 p.2 p.1.2-∫ y,g p.1.1 p.2 y ∂μ
  have hG : Measurable G := (hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).sub
    (hmean.comp (measurable_fst.fst.prodMk measurable_snd))
  have hcap (p : (α×α)×ℝ) : ‖G p‖≤2*M := by
    have hh : ‖∫ y,g p.1.1 p.2 y ∂μ‖≤M := by
      simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun w=>hbound p.1.1 w p.2))
    unfold G
    exact (norm_sub_le _ _).trans (by linarith [hbound p.1.1 p.1.2 p.2,hh])
  obtain ⟨hMg,hCg,hBg⟩ := current_bounded_primitive G hG (2*M) a b h (by positivity) hab hlen hcap
  exact ⟨hMg,fun z w=>hCg (z,w),fun z w t ht=>hBg (z,w) t ht⟩

/-- A jointly measurable centred impulse, with continuous time sections.
The source mean is under the actual hatted law. -/
theorem current_centered_impulse_data {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hr : 0<rCur L) (μ : Measure Phase) [IsProbabilityMeasure μ] :
    let I := Icc L.I.a L.I.b
    let v := currentCenteredImpulse F L χ μ
    (∀ t∈I,Measurable (fun p : Phase×Phase=>v p.1 p.2 t)) ∧
    (∀ z w,ContinuousOn (v z w) I) ∧
    ∀ z w t,t∈I→‖v z w t‖≤2*charge N*(16/(rCur L)^2)*L.I.h := by
  let M := charge N*(16/(rCur L)^2)
  have hM : 0≤M := by unfold M charge; positivity
  have H := current_centered_primitive_data μ (currentImpulseKernel F L χ) M L.I.a L.I.b L.I.h
    hM hL.order hL.len (current_impulse_kernel_cont L χ hχ P Bs T pad Cf cf hF).measurable
    (fun z w t=>current_impulse_kernel_cap L χ hχ P Bs T pad Cf cf hF hr z w t)
  intro I v
  exact ⟨H.1,H.2.1,fun z w t ht=>(H.2.2 z w t ht).trans_eq (by unfold M; ring)⟩

end ChaosF.Proofs
