module
public import ChaosF.Section6.Proofs.CurrentSignedTimeAbsolute
public import ChaosF.Section6.Proofs.CurrentSignedAbsoluteFubini
public import ChaosF.Section6.Proofs.CurrentSignedVisitTime
public import ChaosF.Section6.Proofs.CurrentSignedPairIntegrands

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace ENNReal NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

set_option maxHeartbeats 700000 in
/-- The absolute first moment of a current pair increment, with the
small bound Δ on the frozen displacement difference.  Only current
visit occupation is used; the resulting weight is (q/R²) Δ times
one logarithm. -/
theorem current_signed_pair_absolute (Bs : ℕ→ℝ) :
    ∃ K K₀ K₁ : ℝ,0<K ∧ 0<K₀ ∧ 0<K₁ ∧ ∀ {F : Pred} {N : ℕ},
      ∀ (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N),i≠j →
      ∀ (P : Prof) (T pad Cf cf Λ : ℝ),F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→F.P.Ok →
      scTau N≤pad/2→Cf*scTau N^2≤1/8→
      Real.exp (max 1 Cf*scTau N)≤2→0<F.E.ε N→F.E.ε N≤scRho N→
      scRho N≤scRf N→0<scRf N→0<scBf N→scBf N≤1→8*scRf N≤scBf N→
      2*Cf*scTau N≤scBf N/2→
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N ∧ ‖Tcur F L χ Zh j i t‖≤scRf N)→
      ∀ (p : Pos→ℝ) (B Δ : ℝ),0≤B→0≤Δ→Δ≤scRf N/8→
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤Δ)→
      Measurable p→(∀ x,0≤p x ∧ p x≤B)→(∀ x,1<‖x‖→p x=0)→
      (∀ t∈Icc L.I.a L.I.b,let X := frozenLeftPath F (N:=N) L.I.a (Zh i) t;
        ContDiff ℝ 2 X ∧
        ∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16)→
      ∀ (ν : Measure Pos) [IsProbabilityMeasure ν],(∀ᵐ y ∂ν,‖y‖≤1)→
      let μ := volume.withDensity (fun x=>ENNReal.ofReal (p x))
      ∀ [IsProbabilityMeasure μ] (Lω : ℝ≥0),LipschitzWith Lω F.P.ω→
      (∫ xy,|currentPairValue F L χ Zh i j xy| ∂(μ.prod ν))≤
        (168*Cf*K*B)*(charge N/scRf N^2)*Δ*(K₀+K₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)) := by
  obtain ⟨K,K₀,K₁,hK,hK₀,hK₁,habs⟩ := current_signed_fixed_time_absolute Bs
  refine ⟨K,K₀,K₁,hK,hK₀,hK₁,?_⟩
  intro F N L χ hχ Zh i j hij P T pad Cf cf Λ hF hL hP hpad hsmallτ hexp he heρ hρR hr hb hf₁ hsmall hvel hcur
    p B Δ hB hΔ hΔR hδ hpm hpb hp₀ hjet ν hν hνsupp μ hμ Lω hLω
  let τ := volume.restrict (Icc L.I.a L.I.b)
  let loss := K₀+K₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)
  let w := fun t=>if ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N then min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0
  have hCf : 0≤Cf := hF.env.data.C_pos.le
  have hlog : 0≤Real.logb 2 ((2*scRho N)/(F.E.ε N)) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hLoss : 0≤loss := by unfold loss; positivity
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  obtain ⟨hwI,hwb⟩ := current_signed_visit_time_cap F L Zh i j P Bs T pad Cf cf Λ hF hL hpad hsmallτ
  have hwI' : Integrable w τ := hwI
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
  let A := 3*Cf*(Δ*(K*B*scRf N^(-(3:ℝ))*loss))
  have hA : 0≤A := by unfold A; positivity
  let g := fun t=>A*w t
  have hgi : Integrable g τ := hwI'.const_mul A
  have hbound : ∀ᵐ t ∂τ,∀ᵐ y ∂ν,(∫ x,|(G-J) ((x,y),t)| ∂μ)≤g t := by
    filter_upwards [ht₀] with t ht
    filter_upwards [hνsupp] with y hy
    have h := habs L χ Zh i j hij P T pad Cf cf Λ hF hL hP t ht hexp he heρ hρR hr hb hf₁ hsmall hvel
      (hcur t ht).1 (hcur t ht).2 y hy p B Δ hB hΔ (hδ t ht) hΔR hpm hpb hp₀ (hjet t ht) Lω hLω
    have heq : (fun x => (G-J) ((x,y),t)) =
      fun x=>inner ℝ (fineK F.E F.Kt N (ycur F L χ Zh (currentPairArray Zh i j (x,y)) i j t)-
        fineK F.E F.Kt N (F.rel L.I.a (currentPairArray Zh i j (x,y)) i j t).1)
        (F.coef L.I.a (currentPairArray Zh i j (x,y)) i j t) := by
      funext x
      change G ((x,y),t)-J ((x,y),t)=_
      rw [(hEq (x,y) t ht).1,(hEq (x,y) t ht).2,inner_sub_left]
    have h' : (∫ x,|(G-J) ((x,y),t)| ∂μ)≤(3*Cf*w t)*(Δ*(K*B*scRf N^(-(3:ℝ))*loss)) := by
      have hI : (∫ x,|(G-J) ((x,y),t)| ∂μ)=∫ x,|inner ℝ
          (fineK F.E F.Kt N (ycur F L χ Zh (currentPairArray Zh i j (x,y)) i j t)-
            fineK F.E F.Kt N (F.rel L.I.a (currentPairArray Zh i j (x,y)) i j t).1)
          (F.coef L.I.a (currentPairArray Zh i j (x,y)) i j t)| ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>congrArg abs (congrFun heq x)
      exact hI.le.trans h.2
    exact h'.trans_eq (by unfold g A; ring)
  have htail := current_absolute_time_assembly μ ν τ (G-J) (hiG.sub hiJ) g hgi hbound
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
  simp_rw [hPair,abs_mul,abs_of_nonneg hq]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left htail hq).trans ?_
  unfold g
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwb hA) hq).trans_eq ?_
  change charge N*(A*(56*scRf N))=_
  unfold A loss
  rw [Real.rpow_neg hr.le,Real.rpow_ofNat]
  field_simp [hr.ne']
  <;> ring

end ChaosF.Proofs
