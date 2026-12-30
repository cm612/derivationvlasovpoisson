module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.FrozenMeanFieldIntegral
public import ChaosF.Section6.Proofs.FrozenMeanConcreteJets
public import ChaosF.Section6.Proofs.FrozenMeanTimeJets
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs

theorem frozen_concrete_field_integrals {F : Pred} {N : ℕ} (s t : ℝ) (z : Phase)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) (hR : 0<scRf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (H : ℝ) (hH : 0 ≤ H)
    (hEr : ∀ u∈Icc s F.θ, ContDiff ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) s z u x)) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (fun x => E F.E.f u (frozenLeftPath F (N:=N) s z u x)) x‖ ≤ H*scRf N^2) :
    let r := scRf N
    let U := ball (0:Pos) 3
    let E₁ := fun u x => E F.E.f u (frozenLeftPath F (N:=N) s z u x)
    let f := fun x => ∫ u in Ioc s t, (t-u) • E₁ u x
    let g := fun x => ∫ u in Ioc s t, (t-u) • frozenTangent E₁ u x
    let J := ∫ u in Ioc s t, (t-u)
    ∃ a : Pos, ∃ L : Pos →L[ℝ] Pos,
      g=(fun x => a+L x) ∧ ‖L‖ ≤ (2*Cf)*r*J ∧
      ∀ x∈U, DifferentiableAt ℝ f x ∧ ‖f x-g x‖ ≤ 9*H*r^2*J ∧
        ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ 9*H*r^2*J := by
  let μ := volume.restrict (Ioc s t)
  let V := fun u : ℝ => t-u
  let X := frozenLeftPath F (N:=N) s z
  let τ u := RepulsiveChaos.tpClamp F.E.T u
  let E₁ := fun u x => E F.E.f u (X u x)
  let E₀ := fun u x => E F.E.f (τ u) (X (τ u) x)
  have hμ : ∀ᵐ u ∂μ, u∈Icc s F.θ := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ fun u hu => ⟨hu.1.le,hu.2.trans ht.2⟩
  have hV : Integrable V μ := ((continuousOn_const.sub continuousOn_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hV₀ : ∀ᵐ u ∂μ, 0 ≤ V u := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ fun u hu => sub_nonneg.mpr hu.2
  have hτeq (u : ℝ) (hu : u∈Icc s F.θ) : τ u=u :=
    RepulsiveChaos.tpClamp_of_mem ⟨h.ok.start.trans (h.mem.1.trans hu.1),hu.2.trans h.ok.stop⟩
  have hEeq (u : ℝ) (hu : u∈Icc s F.θ) : E₀ u=E₁ u := by unfold E₀ E₁; rw [hτeq u hu]
  obtain ⟨hXj,_,_⟩ := frozen_left_path_time_meas s P Bs T pad Cf cf h z 0
  have hWin (u : ℝ) (hu : u∈Icc 0 F.E.T) : u∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,hu.1],by linarith [h.env.data.pad_pos,hu.2]⟩
  have hEJ := dns_reference_clamped_field h.env.data (RepulsiveChaos.tpClamp F.E.T)
    (RepulsiveChaos.tpClamp_continuous _) (fun u => hWin _ (RepulsiveChaos.tpClamp_mem h.env.data.T_pos.le u))
  have hJoint : Continuous (Function.uncurry E₀) :=
    hEJ.comp (continuous_fst.prodMk hXj)
  have hC := h.env.data.C_pos.le
  have hjets : ∀ᵐ u ∂μ, ContDiff ℝ 2 (E₀ u) ∧ ‖E₀ u 0‖ ≤ Cf ∧
      ‖fderiv ℝ (E₀ u) 0‖ ≤ (2*Cf)*scRf N ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (E₀ u) x‖ ≤ H*scRf N^2 := by
    filter_upwards [hμ] with u hu
    rw [hEeq u hu]
    have hta : u∈Icc F.α F.θ := ⟨h.mem.1.trans hu.1,hu.2⟩
    have hwin := hWin u ⟨h.ok.start.trans hta.1,hta.2.trans h.ok.stop⟩
    have hf (x : Pos) : ‖E F.E.f u x‖ ≤ Cf := by
      have hh := h.env.base.field_derivatives u hwin (x,0) 0 (by norm_num)
      simpa only [norm_iteratedFDeriv_zero] using hh
    have hLip := (frozen_left_path_lip s P Bs T pad Cf cf h hexp hR z u hta).1
    have hFD : ‖fderiv ℝ (E₁ u) 0‖ ≤ (2*Cf)*scRf N := by
      apply norm_fderiv_le_of_lip' ℝ (by positivity)
      refine Filter.Eventually.of_forall fun x => ?_
      change ‖E F.E.f u (X u x)-E F.E.f u (X u 0)‖ ≤ _
      exact (sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u hwin _ _).trans
        ((mul_le_mul_of_nonneg_left (hLip x 0) hC).trans_eq (by ring))
    exact ⟨(hEr u hu).1,hf _,hFD,(hEr u hu).2⟩
  obtain ⟨he,hL,hErr⟩ := frozen_mean_field_integral μ E₀ hJoint V (measurable_const.sub measurable_id)
    hV hV₀ Cf (2*Cf) (scRf N) H hC (by positivity) hR.le hH hjets
  have hFeq (x : Pos) : (∫ u, V u • E₀ u x ∂μ) = ∫ u, V u • E₁ u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    rw [hEeq u hu]
  have hGeq (x : Pos) : (∫ u, V u • frozenTangent E₀ u x ∂μ) = ∫ u, V u • frozenTangent E₁ u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    unfold frozenTangent
    rw [hEeq u hu]
  have hFf := funext hFeq
  have hGg := funext hGeq
  refine ⟨∫ u, V u • E₀ u 0 ∂μ,∫ u, V u • fderiv ℝ (E₀ u) 0 ∂μ,?_⟩
  simpa only [hFf,hGg,hFeq,hGeq] using And.intro he (And.intro hL hErr)

end ChaosF.S6
