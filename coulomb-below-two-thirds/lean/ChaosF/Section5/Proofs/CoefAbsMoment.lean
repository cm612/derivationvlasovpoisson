module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CoefAbsImpulse
public import ChaosF.Section5.Proofs.FutureStepScales
public import ChaosF.Section5.Proofs.VisitWeightMain

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Uniform conditional second moment of the absolute envelope on
the full nominal past interval, including the core ball. -/
theorem coef_abs_moment (T pad Cf cf : ℝ) (hp : 0<pad) (hCf : 0<Cf) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ t∈Icc 0 T,
      let h := scH N
      let U := coefAbsImpulse E N Cf h t
      h<pad ∧ Measurable (Function.uncurry U) ∧ (∀ z z',0≤U z z' ∧ U z z'=U z' z) ∧
      (∀ z,∫ z',U z z'^2 ∂(RepulsiveChaos.markLaw E.f t)≤C*logScale N^3*charge N^2*h) := by
  obtain ⟨B,u₀,hB,hu₀,hTM⟩ := dns_two_time_mass T pad Cf cf
  obtain ⟨Ns,hNs⟩ := visit_tau_small (min (pad/2) u₀) (lt_min (by positivity) hu₀)
  let C₀ := 2*(1+Cf)
  let C := C₀^2*2*(1+18432*B)*8
  refine ⟨C,by unfold C C₀; positivity,Ns,?_⟩
  intro E hE hET N hN h2 t ht h U
  obtain ⟨hh,hτ,hd,hq,hp',hhτ,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hsmall := hhτ.trans (hNs N hN)
  have hpad : h<pad := by have hh := hsmall.trans (min_le_left _ _); change h≤pad/2 at hh; linarith
  have hhu : h≤u₀ := hsmall.trans (min_le_right _ _)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hεh : E.ε N≤h := by
    unfold Env.ε coreRadius h scH powScale
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hh := hE.beta.1
    norm_num [eta]
    linarith
  have hε1 : E.ε N≤1 := hεh.trans hh1
  have hL : 1≤logScale N := mid_logScale_one_le N h2
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hcW : t-h∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2,hh]⟩
  have hH2 (s t' : ℝ) (w : Phase) (y r : ℝ) (hs : s∈paddedWindow T pad) (ht' : t'∈paddedWindow T pad)
      (hst : 0<t'-s) (hstu : t'-s≤u₀) (hy : 0<y) (hr : 0<r) :
      CoulombCutoff.initialMeasure (E.f s) {w' | ‖w.1-w'.1‖≤y ∧ ‖(E.φ t' s w).1-(E.φ t' s w').1‖≤r}≤
        ENNReal.ofReal (B*min (min (y^3) (r^3)) (y^3*r^3/(t'-s)^3)) := by
    have htr : ∀ s∈paddedWindow T pad,∀ t∈paddedWindow T pad,
      (CoulombCutoff.initialMeasure (E.f s)).map (E.φ t s)=CoulombCutoff.initialMeasure (E.f t) :=
      fun s hs t ht=>im_map (hET ▸ hE.data) (hET ▸ hE.flow) ht hs
    exact hTM E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow) htr s hs t' ht' hst hstu w y r hy hr
  obtain ⟨K,hK1,hK2,hK3,hMoment⟩ := coef_dyadic_second (hET ▸ hE.data) (hET ▸ hE.flow) hB.le hH2 hε hε1
    (hET ▸ htW) (hET ▸ hcW) (hET ▸ htW) (by linarith [hh] : t-h<t) (by linarith) (by linarith) (by linarith)
  let Y := fun z z'=> h+∫ u in Ioc (t-h) t,iq_Ac K E.φ t (t-h) t z z' u
  have hY (z z' : Phase) : 0≤Y z z' := add_nonneg hh.le (integral_nonneg fun u=>iq_Ac_nonneg K E.φ t (t-h) t z z' u)
  have hUn (z z' : Phase) : 0≤U z z' := by
    unfold U coefAbsImpulse
    exact add_nonneg (mul_nonneg hq.le (intervalIntegral.integral_nonneg (by linarith) (fun _ _=>norm_nonneg _))) (by positivity)
  refine ⟨hpad,coef_abs_meas (T:=T) hE hε hh htW hcW,fun z z'=>⟨hUn z z',coef_abs_symm E N Cf h t z z'⟩,?_⟩
  intro z
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f t) := (dns_markLaw_facts hE.data.toDensData t htW).1
  have hφ : ReferenceFlow T pad E.f E.φ := hET ▸ hE.flow
  have hAm : Measurable (fun p : ℝ×Phase=>iq_Ac K E.φ t (t-h) t z p.2 p.1) := iq_Ac_meas (K:=K) hφ (hET ▸ htW) (hET ▸ hcW) (hET ▸ htW) (by linarith : t-h≤t) z
  have hAM := fun u z'=>iq_Ac_le K E.φ t (t-h) t z z' u
  have hA0 := fun u z'=>iq_Ac_nonneg K E.φ t (t-h) t z z' u
  have hU (z' : Phase) : U z z'≤C₀*charge N*Y z z' := by
    have hpt (u : ℝ) (hu : u∈Ioc (t-h) t) :
        ‖E.K N ((E.φ u t z).1-(E.φ u t z').1)‖≤2*(1+iq_Ac K E.φ t (t-h) t z z' u) := by
      rw [iq_Ac_eq hu]
      exact coef_core_dyadic hE.cut hε hK1 _
    have hgm : Measurable (fun u=>iq_Ac K E.φ t (t-h) t z z' u) := by
        have hm := hAm.comp (show Measurable (fun u : ℝ => (u,z')) from measurable_id.prodMk measurable_const)
        exact hm
    have hI : IntegrableOn (fun u=>iq_Ac K E.φ t (t-h) t z z' u) (Ioc (t-h) t) :=
      ic_intOn_Ioc hgm _ _ _ (fun u=>by rw [abs_of_nonneg (hA0 u z')]; exact hAM u z')
    have hW (u : ℝ) (hu : u∈Icc (t-h) t) : u∈paddedWindow E.T pad := (ordConnected_Ioo).out hcW htW hu
    have hC (z : Phase) : ContinuousOn (fun u=>E.φ u t z) (Icc (t-h) t) :=
      fun u hu=>(hE.flow.deriv t htW u (hW u hu) z).continuousAt.continuousWithinAt
    have hF := ((pointwise_core_cont hE.cut hε).comp_continuousOn ((hC z).fst.sub (hC z').fst)).norm
    have hInt : (∫ u in (t-h)..t,‖E.K N ((E.φ u t z).1-(E.φ u t z').1)‖)≤2*Y z z' := by
      rw [intervalIntegral.integral_of_le (by linarith : t-h≤t)]
      refine (setIntegral_mono_on (hF.intervalIntegrable_of_Icc (by linarith : t-h≤t)).1
        (((integrableOn_const measure_Ioc_lt_top.ne).add hI).const_mul 2) measurableSet_Ioc hpt).trans_eq ?_
      rw [integral_const_mul]
      change 2*(∫ u in Ioc (t-h) t,(1:ℝ)+iq_Ac K E.φ t (t-h) t z z' u)=_
      rw [integral_add (integrableOn_const measure_Ioc_lt_top.ne) hI,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith : t-h≤t)]
      unfold Y
      ring
    unfold U coefAbsImpulse C₀
    have hIle := mul_le_mul_of_nonneg_left hInt hq.le
    have hYh : h≤Y z z' := le_add_of_nonneg_right (integral_nonneg (hA0 · z'))
    nlinarith only [hIle,mul_le_mul_of_nonneg_left hYh (show 0≤2*Cf*charge N by positivity)]
  have hYi : Integrable (fun z'=>Y z z'^2) (RepulsiveChaos.markLaw E.f t) := by
    have hM : Measurable (Y z) := measurable_const.add (iq_Y_meas hAm)
    have hbound (z' : Phase) : Y z z'≤h+h*∑ k∈range K,(4:ℝ)^(k+1) := by
      have hgm : Measurable (fun u=>iq_Ac K E.φ t (t-h) t z z' u) := by
        have hm := hAm.comp (show Measurable (fun u : ℝ => (u,z')) from measurable_id.prodMk measurable_const)
        exact hm
      have he := (iq_Y_bounds (by linarith : t-h≤t) hgm (fun u=>hAM u z') (fun u=>hA0 u z')).2
      unfold Y
      rw [sub_sub_cancel] at he
      linarith
    exact (integrable_const ((h+h*∑ k∈range K,(4:ℝ)^(k+1))^2)).mono' (hM.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hY _ _) (hbound w) 2)
  have hlogε : 1+|Real.log (E.ε N)|≤2*logScale N := by
    unfold Env.ε coreRadius
    rw [Real.log_rpow hn,abs_mul,abs_neg,abs_of_nonneg (by linarith [hE.beta.1]),abs_of_nonneg (Real.log_nonneg hn1)]
    have hlogN : Real.log N≤logScale N := by unfold logScale RepulsiveChaos.logScale; exact Real.log_le_log hn (by linarith)
    have hβ : E.β≤1 := by linarith [hE.beta.2]
    nlinarith [mul_le_mul_of_nonneg_right hβ (Real.log_nonneg hn1)]
  have hM' : ∫ z',Y z z'^2 ∂(RepulsiveChaos.markLaw E.f t)≤2*(1+18432*B)*h*(1+|Real.log (E.ε N)|)^3 := by simpa only [Y,sub_sub_cancel] using hMoment z
  calc
    _ ≤ ∫ z',(C₀*charge N)^2*Y z z'^2 ∂(RepulsiveChaos.markLaw E.f t) :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (hYi.const_mul _)
        (ae_of_all _ fun w=>(pow_le_pow_left₀ (hUn z w) (hU w) 2).trans_eq (by ring))
    _ = (C₀*charge N)^2*(∫ z',Y z z'^2 ∂(RepulsiveChaos.markLaw E.f t)) := by rw [integral_const_mul]
    _ ≤ (C₀*charge N)^2*(2*(1+18432*B)*h*(1+|Real.log (E.ε N)|)^3) := mul_le_mul_of_nonneg_left hM' (sq_nonneg _)
    _ ≤ (C₀*charge N)^2*(2*(1+18432*B)*h*(2*logScale N)^3) := by gcongr
    _ = _ := by unfold C; ring

end ChaosF.Proofs
