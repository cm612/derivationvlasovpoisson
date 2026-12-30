module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurReceiverTimeMass
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

/-- Transport the instantaneous conditional moment to the hatted
launch law and apply the time-average lemma. The centre may be any
phase point. -/
theorem cur_receiver_average {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (D : ℝ) (hD : 0≤D) (hμ : μ≤ENNReal.ofReal D • markLaw F.E.f L.I.a)
    (K : Pos→ℝ) (hKm : Measurable K) (hKb : ∀ x,0≤K x ∧ K x≤1)
    (hKs : ∀ x,K (-x)=K x) (M : ℝ) (hM : 0≤M)
    (hmean : ∀ t∈Icc L.I.a L.I.b,∀ x : Pos,∫ z,K (x-z.1) ∂markLaw F.E.f t≤M) :
    let U := fun z z' : Phase=>(1/L.I.h)*∫ t in Icc L.I.a L.I.b,
      K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
    Measurable (Function.uncurry U) ∧ (∀ z z',U z z'=U z' z) ∧
      (∀ z z',0≤U z z' ∧ U z z'≤1) ∧ ∀ z,∫ z',U z z' ∂μ≤D*M := by
  intro U
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have ha := hwin L.I.a ⟨le_rfl,hL.order⟩
  let k := fun t : ℝ=>min L.I.b (max L.I.a t)
  have hk (t : ℝ) : k t∈Icc L.I.a L.I.b := ⟨le_min hL.order (le_max_left _ _),min_le_left _ _⟩
  have hk' (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : k t=t := by simp [k,max_eq_right ht.1,min_eq_right ht.2]
  let path := fun p : ℝ×Phase=>F.E.φ (k p.1) L.I.a p.2
  have hpc : Continuous path := continuousOn_univ.mp
    (hF.env.flow.joint_continuous.comp
      (((continuous_const.min (continuous_const.max continuous_fst)).prodMk
        (continuous_const.prodMk continuous_snd)).continuousOn)
      (fun p _=>⟨hwin _ (hk _),ha,mem_univ _⟩))
  let G := fun p : (Phase×Phase)×ℝ=>K ((path (p.2,p.1.1)).1-(path (p.2,p.1.2)).1)
  have hGm : Measurable G := hKm.comp
    ((hpc.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).fst.sub
      (hpc.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).fst)
  have hGb (p : (Phase×Phase)×ℝ) : 0≤G p ∧ G p≤1 := hKb _
  have hGs (x y : Phase) (t : ℝ) : G ((x,y),t)=G ((y,x),t) := by
    unfold G
    rw [show (path (t,y)).1-(path (t,x)).1= -((path (t,x)).1-(path (t,y)).1) by abel,hKs]
  have hGmean (z : Phase) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : ∫ z',G ((z,z'),t) ∂μ≤D*M := by
    let V := fun y : Phase=>K ((F.E.φ t L.I.a z).1-y.1)
    obtain ⟨hc,hmap⟩ := coarse_reference_transport hF.env.data hF.env.flow ha (hwin t ht)
    have hVm : Measurable V := hKm.comp (measurable_const.sub measurable_fst)
    have hV (y : Phase) : 0≤V y ∧ V y≤1 := hKb _
    let ν := markLaw F.E.f t
    haveI : IsProbabilityMeasure ν := (dns_markLaw_facts hF.env.data.toDensData t (hwin t ht)).1
    have hVi : Integrable V ν := Integrable.of_bound hVm.aestronglyMeasurable 1
      (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (hV y).1]; exact (hV y).2)
    have hdom : μ.map (F.E.φ t L.I.a)≤ENNReal.ofReal D • ν :=
      (coarse_law_transport hF.env.data hF.env.flow ha (hwin t ht) μ 0 (ENNReal.ofReal D) (by rw [zero_smul]; exact bot_le) hμ).2
    have he : (fun z'=>G ((z,z'),t))=V ∘ F.E.φ t L.I.a := by
      funext z'; simp only [G,path,hk' t ht,V,Function.comp_apply]
    rw [he]
    change (∫ y,V (F.E.φ t L.I.a y) ∂μ)≤_
    rw [←integral_map hc.measurable.aemeasurable hVm.aestronglyMeasurable]
    calc
      _ ≤ ∫ y,V y ∂(ENNReal.ofReal D • ν) := integral_mono_measure hdom
        (ae_of_all _ fun y=>(hV y).1) (hVi.smul_measure ENNReal.ofReal_ne_top)
      _ = D*(∫ y,V y ∂ν) := by rw [integral_smul_measure,ENNReal.toReal_ofReal hD,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmean t ht _) hD
  let U' := fun z z' : Phase=>(1/L.I.h)*∫ t in Icc L.I.a L.I.b,G ((z,z'),t)
  have he : U=U' := by
    funext z z'
    unfold U U'
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [G,path,hk' t ht]
  rw [he]
  exact cur_time_average_mass μ L.I.a L.I.b L.I.h (D*M) hL.order hh hL.len (mul_nonneg hD hM) G hGm hGb hGs hGmean

end ChaosF.Proofs
