module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter Topology

/-- Continuity at the soft core's origin, as well as away from it.
The reference configuration need not have distinct positions. -/
theorem pointwise_core_cont {ζ : ℝ→ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0<ε) :
    Continuous (coreForce ζ ε) := by
  have hs : 0<1-sigmaStar := by norm_num [sigmaStar,eta]
  refine continuous_iff_continuousAt.2 fun x=>?_
  by_cases hx : x=0
  · subst x
    have hcont : ContinuousAt (fun y : Pos=>ε^(-2:ℝ)*(‖y‖/ε)^(1-sigmaStar)) 0 :=
      continuousAt_const.mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inr hs.le))
    have hev : ∀ᶠ y in 𝓝 (0:Pos),‖y‖<3*ε/4 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp only [norm_zero]; linarith)
    have hn : ContinuousAt (fun y : Pos=>‖coreForce ζ ε y‖) 0 := by
      refine hcont.congr ?_
      filter_upwards [hev] with y hy
      by_cases hy0 : y=0
      · subst y; simp [coreForce,Real.zero_rpow hs.ne']
      · have hr : ‖y‖/ε≤3/4 := (div_le_iff₀ hε).2 (by linarith)
        have hz := hζ.one_of_le _ (div_nonneg (norm_nonneg _) hε.le) hr
        have hnx : ‖y‖≠0 := norm_ne_zero_iff.2 hy0
        rw [coreForce,if_neg hy0,coreProfile,hz,one_mul,sub_self,zero_mul,add_zero,
          norm_smul,norm_smul,norm_inv,norm_norm,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hnx,mul_one]
    change Tendsto (coreForce ζ ε) (𝓝 (0:Pos)) (𝓝 (coreForce ζ ε 0))
    rw [show coreForce ζ ε 0=0 by simp [coreForce],tendsto_zero_iff_norm_tendsto_zero]
    change Tendsto (fun y : Pos=>‖coreForce ζ ε y‖) (𝓝 0) (𝓝 ‖coreForce ζ ε 0‖) at hn
    simpa [coreForce] using hn
  · have hr : 0<‖x‖/ε := div_pos (norm_pos_iff.2 hx) hε
    have hζc : ContinuousAt ζ (‖x‖/ε) := hζ.smooth.continuousOn.continuousAt (Ici_mem_nhds hr)
    have hg : ContinuousAt (coreProfile ζ) (‖x‖/ε) := by
      unfold coreProfile
      exact (hζc.mul (continuousAt_id.rpow_const (Or.inl hr.ne'))).add
        ((continuousAt_const.sub hζc).mul (continuousAt_id.rpow_const (Or.inl hr.ne')))
    have hp : ContinuousAt (fun y : Pos=>coreProfile ζ (‖y‖/ε)) x :=
      ContinuousAt.comp (f:=fun y : Pos=>‖y‖/ε) hg (continuous_norm.div_const ε).continuousAt
    have hc : ContinuousAt (fun y : Pos=>(ε^(-2:ℝ)*coreProfile ζ (‖y‖/ε)) • (‖y‖⁻¹ • y)) x :=
      (continuousAt_const.mul hp).smul ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [coreForce,hy]

/-- Field continuity on the actual step, using the existing
clamped Vlasov field continuity theorem. -/
theorem pointwise_field_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (hI : I.InTime E.T) (back : Bool) (Z : ℝ→Config N) (i : Fin N) :
    ContinuousOn (fun u=>ChaosF.E E.f u (I.ref E Z back u i).1) (Icc I.a I.b) := by
  have hp := hE.data.pad_pos
  have hw (t : ℝ) (ht : t∈Icc I.a I.b) : t∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,ht.1],by linarith [hI.stop,ht.2]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  let k := fun t : ℝ=>max I.a (min t I.b)
  have hk : Continuous k := by unfold k; fun_prop
  have hkI (t : ℝ) : k t∈Icc I.a I.b := ⟨le_max_left _ _,max_le hI.order (min_le_right _ _)⟩
  have hke (t : ℝ) (ht : t∈Icc I.a I.b) : k t=t := by unfold k; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hfield := dns_reference_clamped_field hE.data k hk (fun t=>hw _ (hkI t))
  have href : ContinuousOn (fun u=>I.ref E Z back u i) (Icc I.a I.b) := by
    unfold Step.ref Env.bar
    exact hE.flow.joint_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      (fun t ht=>⟨hw t ht,hw _ hf,mem_univ _⟩)
  have hmap : ContinuousOn (fun u=>(u,(I.ref E Z back u i).1)) (Icc I.a I.b) :=
    continuous_id.continuousOn.prodMk href.fst
  have hcomp := hfield.continuousOn.comp hmap (mapsTo_univ _ _)
  refine hcomp.congr ?_
  intro t ht
  simp only [Function.comp_apply,hke t ht]
end ChaosF.Proofs
