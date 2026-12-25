module
public import ChaosF.Section6.Proofs.CurrentSignedTimeMean
public import ChaosF.Section6.Proofs.CurrentSignedPairIntegrands

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace ENNReal NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

set_option maxHeartbeats 700000 in
/-- Integrate the eighth-order conditional cancellation on the
actual current interval, on the product of the endpoint laws.
The bound uses the current visit weight, not the full τ horizon. -/
theorem current_signed_pair_mean (M : ℝ) (hM : 2≤M) :
    ∃ K : ℝ,0<K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ→ℝ},
      ∀ (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N),i≠j →
      ∀ (P : Prof) (T pad Cf cf Λ : ℝ),F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→F.P.Ok →
      Real.exp (max 1 Cf*scTau N)≤2→0<F.E.ε N→F.E.ε N≤scRho N→
      scRho N≤scRf N→0<scRf N→0<scBf N→scBf N≤1→8*scRf N≤scBf N→
      2*Cf*scTau N≤scBf N/2→
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N ∧ ‖Tcur F L χ Zh j i t‖≤scRf N)→
      ∀ (b p : Pos→ℝ) (H D₀ : ℝ),0≤H→0≤D₀→D₀*scRf N≤1/2→9*H*scRf N≤1/16→
      (∀ t∈Icc L.I.a L.I.b,let X := frozenLeftPath F (N:=N) L.I.a (Zh i) t;
        ContDiff ℝ 2 X ∧ (∀ x,‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) ∧
        ∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16)→
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3)→Measurable b→Integrable b→
      (∀ x,0≤b x)→(∀ x,1<‖x‖→b x=0)→
      (∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j b x‖≤M)→
      Measurable p→(∀ x,0≤p x)→(∀ x,|p x-b x|≤D₀*scRf N*b x)→
      ∀ (ν : Measure Pos) [IsProbabilityMeasure ν],(∀ᵐ y ∂ν,‖y‖≤1)→
      let μ := volume.withDensity (fun x=>ENNReal.ofReal (p x))
      ∀ [IsProbabilityMeasure μ] (Lω : ℝ≥0),LipschitzWith Lω F.P.ω→
      let C := 2*Cf+4*(3*Cf*D₀+8*Cf+8*(Lω:ℝ)*Cf)
      |∫ xy,currentPairValue F L χ Zh i j xy ∂(μ.prod ν)|≤
        (8*Real.pi*(2+max 0 (Bs 0))*K*C)*((scRho N/scRf N)^8+9*H*scRf N+scRf N/scBf N)*
          F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) i j := by
  obtain ⟨K,hK,hmean⟩ := current_signed_fixed_time_mean M hM
  refine ⟨K,hK,?_⟩
  intro F N Bs L χ hχ Zh i j hij P T pad Cf cf Λ hF hL hP hexp he heρ hρR hr hb hf₁ hsmall hvel hcur
    b p H D₀ hH hD₀ hε hη hjet hbs hbm hbi hbn hb₀ hbJ hpm hpn hpb ν hν hνsupp μ hμ Lω hLω C
  let τ := volume.restrict (Icc L.I.a L.I.b)
  let B := (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))
  let loss := (scRho N/scRf N)^8+9*H*scRf N+scRf N/scBf N
  let w := fun t=>if ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N then min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0
  let w' := fun t=>if ‖(xvRel (F:=F) L.I.a i j (Zh,t)).1‖≤7*scRf N then min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0
  have hCf : 0≤Cf := hF.env.data.C_pos.le
  have hρ0 := he.le.trans heρ
  have hB : 0≤B := by unfold B; positivity
  have hC : 0≤C := by unfold C; positivity
  have hLoss : 0≤loss := by unfold loss; positivity
  have hT (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈Icc 0 F.E.T :=
    ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  haveI : IsFiniteMeasure τ := ⟨by simp [τ,measure_Icc_lt_top]⟩
  have hw'm : Measurable w' := Measurable.ite
    (measurableSet_le (((xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp
      (measurable_const.prodMk measurable_id)).fst.norm) measurable_const) measurable_const measurable_const
  have hw'I : Integrable w' τ := Integrable.of_bound hw'm.aestronglyMeasurable 1
    (ae_of_all _ fun t=>by unfold w'; split_ifs <;> rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] <;>
      first | exact min_le_left _ _ | norm_num)
  have hwI : Integrable w τ := hw'I.congr ((ae_restrict_iff' measurableSet_Icc).mpr
    (ae_of_all _ fun t ht=>by unfold w' w; rw [xv_rel_eq L.I.a i j (Zh,t) (hT t ht)]))
  obtain ⟨G,J,hG,hJ,hEq,hcap⟩ := current_pair_integrands F L χ hχ Zh i j P Bs T pad Cf cf Λ hF hL (by rw [←hF.prof]; exact hP) heρ
  let cap := (2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹*(2*Cf)
  have hiG : Integrable G ((μ.prod ν).prod τ) := Integrable.of_bound hG.aestronglyMeasurable cap (by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hG.norm measurable_const)).mpr
    exact ae_of_all _ fun xy=> (ae_restrict_mem measurableSet_Icc).mono (fun t ht=>by
      simpa only [Real.norm_eq_abs] using (hcap xy t ht).1))
  have hiJ : Integrable J ((μ.prod ν).prod τ) := Integrable.of_bound hJ.aestronglyMeasurable cap (by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hJ.norm measurable_const)).mpr
    exact ae_of_all _ fun xy=> (ae_restrict_mem measurableSet_Icc).mono (fun t ht=>by
      simpa only [Real.norm_eq_abs] using (hcap xy t ht).2))
  have ht₀ : ∀ᵐ t ∂τ,t∈Icc L.I.a L.I.b := ae_restrict_mem measurableSet_Icc
  let g := fun t=>2*(w t*B*C*loss)
  have hgi : Integrable g τ := by
    have h := hwI.const_mul (2*B*C*loss)
    convert h using 1
    funext t
    unfold g
    ring
  have hbound : ∀ᵐ t ∂τ,∀ᵐ y ∂ν,|∫ x,(G-J) ((x,y),t) ∂μ|≤g t := by
    filter_upwards [ht₀] with t ht
    filter_upwards [hνsupp] with y hy
    have hIG : Integrable (fun x=>G ((x,y),t)) μ := Integrable.of_bound
      (hG.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)).aestronglyMeasurable cap
      (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using (hcap (x,y) t ht).1)
    have hIJ : Integrable (fun x=>J ((x,y),t)) μ := Integrable.of_bound
      (hJ.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)).aestronglyMeasurable cap
      (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using (hcap (x,y) t ht).2)
    have hM₁ := hmean L χ Zh i j hij P T pad Cf cf Λ hF hL hP t ht hexp he heρ hρR hr hb hf₁ hsmall hvel
      (hcur t ht).1 (hcur t ht).2 y hy b p H D₀ hH hD₀ hε hη (hjet t ht) hbs hbm hbi hbn hb₀ hbJ
      hpm hpn hpb Lω hLω true
    have hM₂ := hmean L χ Zh i j hij P T pad Cf cf Λ hF hL hP t ht hexp he heρ hρR hr hb hf₁ hsmall hvel
      (hcur t ht).1 (hcur t ht).2 y hy b p H D₀ hH hD₀ hε hη (hjet t ht) hbs hbm hbi hbn hb₀ hbJ
      hpm hpn hpb Lω hLω false
    have hGT : |∫ x,G ((x,y),t) ∂μ|≤w t*B*C*loss := by
      change _ ≤ _
      simpa only [fun x=> (hEq (x,y) t ht).1,w,B,C,loss,μ,if_true] using hM₁
    have hJT : |∫ x,J ((x,y),t) ∂μ|≤w t*B*C*loss := by
      simpa only [fun x=> (hEq (x,y) t ht).2,w,B,C,loss,μ,Bool.false_eq_true,if_false] using hM₂
    change |∫ x,G ((x,y),t)-J ((x,y),t) ∂μ|≤g t
    rw [integral_sub hIG hIJ]
    exact (abs_sub _ _).trans ((add_le_add hGT hJT).trans_eq (by unfold g; ring))
  have htail := frozen_signed_time_assembly μ ν τ (G-J) (hiG.sub hiJ) g hgi hbound
  have hq : 0≤charge N := by unfold charge; positivity
  have hPair (xy : Pos×Pos) : currentPairValue F L χ Zh i j xy=charge N*∫ t,(G-J) (xy,t) ∂τ := by
    have hi₁ : Integrable (fun t=>G (xy,t)) τ := Integrable.of_bound
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable cap
      (ht₀.mono fun t ht=>by simpa only [Real.norm_eq_abs] using (hcap xy t ht).1)
    have hi₂ : Integrable (fun t=>J (xy,t)) τ := Integrable.of_bound
      (hJ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable cap
      (ht₀.mono fun t ht=>by simpa only [Real.norm_eq_abs] using (hcap xy t ht).2)
    unfold currentPairValue currentSignedWeight Pred.workAt
    change charge N*(∫ t,inner ℝ (fineK F.E F.Kt N
        (ycur F L χ Zh (currentPairArray Zh i j xy) i j t)) (F.coef L.I.a (currentPairArray Zh i j xy) i j t) ∂τ)-
      charge N*(∫ t,inner ℝ (fineK F.E F.Kt N
        (F.rel L.I.a (currentPairArray Zh i j xy) i j t).1) (F.coef L.I.a (currentPairArray Zh i j xy) i j t) ∂τ)=_
    rw [←mul_sub]
    congr 1
    have he₁ : (∫ t,inner ℝ (fineK F.E F.Kt N
        (ycur F L χ Zh (currentPairArray Zh i j xy) i j t)) (F.coef L.I.a (currentPairArray Zh i j xy) i j t) ∂τ)=∫ t,G (xy,t) ∂τ :=
      integral_congr_ae (ht₀.mono fun t ht=>(hEq xy t ht).1.symm)
    have he₂ : (∫ t,inner ℝ (fineK F.E F.Kt N
        (F.rel L.I.a (currentPairArray Zh i j xy) i j t).1) (F.coef L.I.a (currentPairArray Zh i j xy) i j t) ∂τ)=∫ t,J (xy,t) ∂τ :=
      integral_congr_ae (ht₀.mono fun t ht=>(hEq xy t ht).2.symm)
    rw [he₁,he₂]
    exact (integral_sub hi₁ hi₂).symm
  simp_rw [hPair]
  rw [integral_const_mul,abs_mul,abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left htail hq).trans_eq ?_
  have hgEq : g=fun t=>(2*B*C*loss)*w t := by funext t; unfold g; ring
  rw [hgEq,integral_const_mul]
  change charge N*((2*B*C*loss)*(∫ t,w t ∂τ))=_
  unfold B loss Pred.Jw
  change _=(8*Real.pi*(2+max 0 (Bs 0))*K*C)*_*(charge N*scRho N/scRf N^3*∫ t,w t ∂τ)
  rw [Real.rpow_neg hr.le,Real.rpow_ofNat]
  ring

end ChaosF.Proofs
