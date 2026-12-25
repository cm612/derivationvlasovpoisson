module
public import ChaosF.Section5.Proofs.LightImpulseMean
public import ChaosF.Section2.Proofs.LikRateBias
public import ChaosF.Section5.Proofs.CoefClassPair

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S5

noncomputable def lightMeanImpulse {N : ℕ} (E : Env) (I : Step N) (back : Bool) (z : Phase) : Phase :=
  impulseVec I.h (I.from' back) (I.to' back) (fun u=>((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1)

/-- True conditional reference mean of the full core impulse
differs from the subtracted reference field by the cutoff bias
and the exact N/(N-1) correction. -/
theorem light_full_mean_bias (Cf cf : ℝ) (hCf : 0<Cf) :
    ∃ C : ℝ,0<C ∧ ∀ E : Env,∀ pad : ℝ,E.Good pad Cf cf→∀ N : ℕ,2≤N→
      ∀ I : Step N,I.InTime E.T→0<I.h→I.h<pad→0<E.ε N→E.ε N≤1→
      ∀ back z,‖(∫ w,lightKernelImpulse (E.K N) E I back z w ∂(RepulsiveChaos.markLaw E.f I.b))-
        lightMeanImpulse E I back z‖≤C*charge N*I.h*((E.ε N)^2+charge N) := by
  let D := (Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*(8*(volume (Metric.ball (0:Pos) 1)).toReal+4*Real.pi)
  have hD : 0≤D := by
    unfold D
    exact mul_nonneg (mul_nonneg hCf.le (integral_nonneg fun _=>Real.exp_nonneg _)) (by positivity)
  let C := 1+D+2*Cf
  have hC : 0<C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro E pad hE N hN I ht hh hpad hε hε1 back z
  let μ := RepulsiveChaos.markLaw E.f I.b
  let F := fun u w=>charge N • E.K N ((E.φ u I.b z).1-(E.φ u I.b w).1)
  let A := fun u=>∫ w,F u w ∂μ
  let G := fun u=>((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1
  let s := I.from' back
  let t := I.to' back
  have hNR : (2:ℝ)≤N := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by linarith
  have hn' : 0<(N:ℝ)-1 := by linarith
  have hq : 0<charge N := by unfold charge; positivity
  have hK := pointwise_core_cont hE.cut hε
  have hKb (x : Pos) : ‖E.K N x‖≤2/(E.ε N)^2 := by
    have hm : 0<max (E.ε N) ‖x‖ := hε.trans_le (le_max_left _ _)
    exact (cap_core_bound hE.cut hε x).trans
      ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (pow_pos hm 2) (pow_pos hε 2)).2
        (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
  obtain ⟨hmean,hAi,hAiw⟩ := light_kernel_impulse_mean hE I ht hh (E.K N) hK (2/(E.ε N)^2) (by positivity) hKb back z
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hIcc : uIcc s t=Icc I.a I.b := by cases back <;> simp [s,t,Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hW : Icc I.a I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out ha hb hu
  have hG : ContinuousOn G (uIcc s t) := by
    let k := fun u=>max (min s t) (min u (max s t))
    have hsc : s∈paddedWindow E.T pad := by cases back <;> simp [s,Step.from',ha,hb]
    have htc : t∈paddedWindow E.T pad := by cases back <;> simp [t,Step.to',ha,hb]
    have he := (ib_E_cont hE.data hE.flow hb hsc htc z).const_smul (((N:ℝ)-1)⁻¹)
    apply he.continuousOn.congr
    intro u hu
    change G u=((N:ℝ)-1)⁻¹ • ChaosF.E E.f (k u) (E.φ (k u) I.b z).1
    unfold G k
    rw [ib_clamp_id hu]
  have hGw : ContinuousOn (fun u=>((t-u)/I.h) • G u) (uIcc s t) :=
    (show Continuous (fun u:ℝ=>(t-u)/I.h) by fun_prop).continuousOn.smul hG
  have hqdiff : |charge N-((N:ℝ)-1)⁻¹|≤2*(charge N)^2 := by
    unfold charge
    have he : (N:ℝ)⁻¹-((N:ℝ)-1)⁻¹= -(1/((N:ℝ)*((N:ℝ)-1))) := by field_simp [hn.ne',hn'.ne']; ring
    rw [he,abs_neg,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (mul_pos hn hn')).2
    field_simp [hn.ne']
    nlinarith
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : ‖A u-G u‖≤C*charge N*((E.ε N)^2+charge N) := by
    have huW := hW hu
    have htrans : A u=charge N • RepulsiveChaos.forceMean (E.K N) E.f u (E.φ u I.b z).1 := by
      unfold A F RepulsiveChaos.forceMean
      rw [integral_smul,← im_map hE.data hE.flow huW hb]
      congr 1
      exact (integral_map (im_slice_cont hE.flow hb huW).aemeasurable
        (f:=fun w : Phase=>E.K N ((E.φ u I.b z).1-w.1))
        ((hK.comp (continuous_const.sub continuous_fst)).measurable.aestronglyMeasurable)).symm
    have hfield : ‖ChaosF.E E.f u (E.φ u I.b z).1‖≤Cf := by
      have he := hE.data.field_score_derivatives u huW (E.φ u I.b z) 0 (by omega)
      rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at he
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans he
    have hbias := lk_rb_bias hE.cut hE.data.toRepulsive huW hε hε1 (E.φ u I.b z).1
    rw [htrans]
    unfold G
    rw [show charge N • RepulsiveChaos.forceMean (E.K N) E.f u (E.φ u I.b z).1-
        ((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1=
      charge N • (RepulsiveChaos.forceMean (E.K N) E.f u (E.φ u I.b z).1-ChaosF.E E.f u (E.φ u I.b z).1)+
        (charge N-((N:ℝ)-1)⁻¹) • ChaosF.E E.f u (E.φ u I.b z).1 by rw [smul_sub,sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hq.le,Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left hbias hq.le
    have h2 := mul_le_mul hqdiff hfield (norm_nonneg _) (by positivity)
    change charge N*‖RepulsiveChaos.forceMean (E.K N) E.f u (E.φ u I.b z).1-ChaosF.E E.f u (E.φ u I.b z).1‖≤charge N*(D*(E.ε N)^2) at h1
    unfold C
    nlinarith only [h1,h2,mul_nonneg (show 0≤charge N*(E.ε N)^2 by positivity) (show 0≤1+2*Cf by positivity),mul_nonneg (show 0≤(charge N)^2 by positivity) (show 0≤1+D by linarith)]
  change ‖(∫ w,lightKernelImpulse (E.K N) E I back z w ∂μ)-impulseVec I.h s t G‖≤_
  rw [hmean,←light_impulse_sub I.h s t A G hAi hG.intervalIntegrable hAiw hGw.intervalIntegrable]
  exact (light_impulse_bound I.a I.b I.h (C*charge N*((E.ε N)^2+charge N)) ht.order hh ht.length
    (by positivity) back (fun u=>A u-G u) hpoint).trans_eq (by ring)

end ChaosF.Proofs
