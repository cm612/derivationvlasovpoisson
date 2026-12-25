module
public import ChaosF.Section6.Proofs.CurrentSignedProjection
public import ChaosF.Section6.Proofs.CurrentSignedPairIntegrands
public import ChaosF.Section6.Proofs.FrozenMeanConcreteScore
public import ChaosF.Section7.Proofs.SignedIncrUniformFineTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal RealInnerProductSpace NNReal

set_option maxHeartbeats 750000 in
/-- The actual current signed pair value is bounded by the frozen
displacement times q/epsilon²; the uniform core bound is indispensable
because the constant is chosen before the environment. -/
theorem current_signed_pair_linear_cap (Bs : ℕ→ℝ) (Cf : ℝ) (hCf : 0≤Cf) :
    ∃ C : ℝ,0<C ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N)
      (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N)
      (P : Prof) (T pad cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : F.P.Ok)
      (hexp : Real.exp (max 1 Cf*scTau N)≤2) (he : 0<F.E.ε N) (heρ : F.E.ε N≤scRho N)
      (hρR : scRho N≤scRf N) (hr : 0<scRf N) (hb : 0<scBf N) (hb₁ : scBf N≤1)
      (hspace : 8*scRf N≤scBf N) (hvel : 2*Cf*scTau N≤scBf N/2)
      (Lω : ℝ≥0) (hLω : LipschitzWith Lω F.P.ω)
      (Δ D : ℝ) (hΔ : 0≤Δ) (hD : 0≤D)
      (hsmall : 2*Cf*scTau N+4*scRf N+D≤scBf N/4)
      (hcur₁ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N)
      (hcur₂ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh j i t‖≤scRf N)
      (hcur : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤Δ)
      (hcur' : ∀ t∈Icc L.I.a L.I.b,‖deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t‖≤D),
      |currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤C*(charge N/(F.E.ε N)^2)*Δ := by
  obtain ⟨C,hC,hcap⟩ := signed_incr_fine_time_cap_uniform Bs Cf hCf
  refine ⟨C*(6*Cf+1),by positivity,?_⟩
  intro F N L χ hχ Zh ξ hξ i j P T pad cf Λ hF hL hP hexp he heρ hρR hr hb hb₁ hspace hvel Lω hLω Δ D hΔ hD hsmall hcur₁ hcur₂ hcur hcur'
  let Z := shift Zh ξ
  let Y := fun t=>(F.rel L.I.a Z i j t).1
  let V := F.coef L.I.a Z i j
  let K := fineK F.E F.Kt N
  let I := Icc L.I.a L.I.b
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hz : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  obtain ⟨Q₁,hQ₁,hQ₁'⟩ := current_tcur_extension F L χ hχ Zh i j hF.env hF.two ha hz hL.order
  obtain ⟨Q₂,hQ₂,hQ₂'⟩ := current_tcur_extension F L χ hχ Zh j i hF.env hF.two ha hz hL.order
  let Q := fun t=>Q₁ t-Q₂ t
  have hQ : ContDiff ℝ 1 Q := hQ₁.sub hQ₂
  have hEq (t : ℝ) (ht : t∈I) : Q t=Tcur F L χ Zh i j t-Tcur F L χ Zh j i t := by
    unfold Q; rw [(hQ₁' t ht).1,(hQ₂' t ht).1]
  have hQb (t : ℝ) (ht : t∈I) : ‖Q t‖≤Δ := by rw [hEq t ht]; exact hcur t ht
  have hQd (t : ℝ) (ht : t∈I) : ‖deriv Q t‖≤D := by
    change ‖deriv (Q₁-Q₂) t‖≤D
    rw [deriv_sub (hQ₁.differentiable (by simp) t) (hQ₂.differentiable (by simp) t),
      (hQ₁' t ht).2,(hQ₂' t ht).2]
    exact hcur' t ht
  have hY' (t : ℝ) (ht : t∈I) : Y t+Q t=ycur F L χ Zh Z i j t := by
    rw [hEq t ht]
    unfold Y ycur
    abel
  have hT (t : ℝ) (ht : t∈I) : t∈Icc 0 F.E.T := ⟨ha.trans ht.1,ht.2.trans hz⟩
  let Y' := fun t=>(xvRel (F:=F) L.I.a i j (Z,t)).1
  let V' := fun t=>frozenScoreExt (F:=F) L.I.a i j (Z,t)
  have hYm : Measurable Y' := ((xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp (measurable_const.prodMk measurable_id)).fst
  have hVm : Measurable V' := (frozen_score_ext_meas L.I.a i j P Bs T pad Cf cf hF hP).comp (measurable_const.prodMk measurable_id)
  have hYe (t : ℝ) (ht : t∈I) : Y' t=Y t := congrArg Prod.fst (xv_rel_eq L.I.a i j (Z,t) (hT t ht))
  have hVe (t : ℝ) (ht : t∈I) : V' t=V t := frozen_score_ext_eq L.I.a i j (Z,t) (hT t ht)
  have hKm : Measurable K := ((pi_core_continuous hF.env.cut he).sub hF.ok.smoothed.smooth.continuous).measurable
  have hbound (x : Pos) : ‖K x‖≤(2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹ := by
    refine (cap_fine_bound hF.env.cut hF.ok.smoothed he heρ x).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ he.le (le_max_left _ _) 2)) (by positivity)
  have hI (δ : ℝ→Pos) (hδ : Measurable δ) :
      IntegrableOn (fun t=>inner ℝ (K (Y t+δ t)) (V t)) I := by
    let G := fun t=>inner ℝ (K (Y' t+δ t)) (V' t)
    have hG : Measurable G := (hKm.comp (hYm.add hδ)).inner hVm
    have hG' : IntegrableOn G I := by
      letI : IsFiniteMeasure (volume.restrict I) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      apply Integrable.of_bound hG.aestronglyMeasurable ((2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹*(2*Cf))
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Icc)] with t ht
      rw [Real.norm_eq_abs]
      change |inner ℝ (K (Y' t+δ t)) (V' t)|≤_
      rw [hVe t ht]
      have hv := frozen_coef_uniform L.I.a Z P Bs T pad Cf cf hF hP i j t
        ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbound _) hv (norm_nonneg _) (by positivity))
    exact hG'.congr_fun (fun t ht=>by unfold G; rw [hYe t ht,hVe t ht]) measurableSet_Icc
  have hI₁ := hI Q hQ.continuous.measurable
  have hI₂ : IntegrableOn (fun t=>inner ℝ (K (Y t)) (V t)) I := by simpa using hI (fun _=>0) measurable_const
  have hInt : IntegrableOn (fun t=>inner ℝ (K (Y t+Q t)-K (Y t)) (V t)) I := by
    have H := hI₁.sub hI₂
    apply H.congr_fun _ measurableSet_Icc
    intro t _
    change inner ℝ (K (Y t+Q t)) (V t)-inner ℝ (K (Y t)) (V t)=_
    exact (inner_sub_left _ _ _).symm
  have hWeight : currentSignedWeight F L χ Zh Z i j=charge N*(∫ t in I,inner ℝ (K (Y t+Q t)-K (Y t)) (V t)) := by
    unfold currentSignedWeight Pred.workAt
    rw [←mul_sub,←integral_sub]
    · apply congrArg (fun a : ℝ=>charge N*a)
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [inner_sub_left,hY' t ht]
    · exact hI₁.congr_fun (fun t ht=>by dsimp only; rw [hY' t ht]) measurableSet_Icc
    · exact hI₂
  rw [hWeight]
  by_cases hfast : scBf N/2≤‖(F.rel L.I.a Zh i j F.α).2‖
  swap
  · have hzero := current_signed_slow_gate F L Zh ξ hξ i j P Bs T pad Cf cf hF hP hexp hb hspace (le_of_not_ge hfast)
    have hEq : (∫ t in I, inner ℝ (K (Y t+Q t)-K (Y t)) (V t))=0 := by
      simp only [V,Z,hzero,inner_zero_right,integral_zero]
    rw [hEq,mul_zero,abs_zero]
    unfold charge
    positivity
  let w := ‖(F.rel L.I.a Zh i j F.α).2‖
  have hw : 0<w := (half_pos hb).trans_le hfast
  obtain ⟨e,he',hproj⟩ := current_signed_projection L χ Zh ξ hξ i j P Bs T pad Cf cf Λ hF hL hexp hb D hD hsmall hfast Q hQ hQd
  have hV (t : ℝ) (ht : t∈I) (hδ : K (Y t+Q t)-K (Y t)≠0) : ‖V t‖≤(6*Cf)*(w/2) := by
    by_cases hh : ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N
    swap
    · have H := current_signed_coarse_gate F L χ Zh ξ hξ i j P Bs T pad Cf cf Λ hF hL hexp hr he heρ hρR t ht (hcur₁ t ht) (hcur₂ t ht) (lt_of_not_ge hh)
      exfalso
      apply hδ
      rw [hY' t ht]
      unfold Y K Z
      rw [H.1,H.2,sub_self]
    have H := frozen_mean_concrete_score L.I.a Zh ξ hξ i j t ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
      P Bs T pad Cf cf hF hP Lω hLω hexp hr hb hb₁ hspace hvel hfast hh
    exact H.2.1.trans (by change 3*Cf*min 1 w≤_; nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 w) hCf])
  have hMeas : AEMeasurable (fun p : ℝ×ℝ=>ENNReal.ofReal ‖fderiv ℝ K (Y p.1+p.2 • Q p.1)‖)
      ((volume.restrict I).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    have hm : Measurable (fun p : ℝ×ℝ=>ENNReal.ofReal ‖fderiv ℝ K (Y' p.1+p.2 • Q p.1)‖) :=
      ((measurable_fderiv ℝ K).comp ((hYm.comp measurable_fst).add
        (measurable_snd.smul (hQ.continuous.measurable.comp measurable_fst)))).norm.ennreal_ofReal
    apply hm.aemeasurable.congr
    have haep : ∀ᵐ p ∂((volume.restrict I).prod (volume.restrict (Icc (0:ℝ) 1))),p.1∈I := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst (show MeasurableSet I from measurableSet_Icc))).2
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Icc)] with t ht
      exact ae_of_all _ fun _=>ht
    filter_upwards [haep] with p hp
    rw [hYe p.1 hp]
  have H := hcap (F:=F) (N:=N) hF.env.cut hF.env.core he heρ hF.ok.smoothed
    L.I.a L.I.b (w/2) Δ (6*Cf) (half_pos hw) hΔ (by positivity) Y Q V e he' hQb hproj hInt hV hMeas
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hC]) (by unfold charge; positivity)) hΔ)

end ChaosF.Proofs
