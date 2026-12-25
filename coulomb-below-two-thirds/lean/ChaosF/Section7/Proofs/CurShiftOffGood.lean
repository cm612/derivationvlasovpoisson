module
public import ChaosF.Section6.Proofs.OffsetsToProduct

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Joint measurability of the conditional offset density. -/
theorem cur_offdens_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N) :
    Measurable (fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)) := by
  have hs : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩
  have hfc := od_slice_cont hF.env.data hs
  have hψ : Continuous F.P.ψ := by rw [hF.prof]; exact hP.ψ.smooth.continuous
  have hj : Continuous (fun p : Phase×Pos=>F.P.ψ p.2 * F.E.f s (p.1.1-scRf N • p.2,p.1.2)) :=
    (hψ.comp continuous_snd).mul (hfc.comp (by fun_prop))
  have hhatm : Measurable (F.hatDens N s) := (hj.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure Pos))).measurable
  exact ENNReal.measurable_ofReal.comp (hj.measurable.div (hhatm.comp measurable_fst))

/-- Measurability of the bad conditional probability as a function of
the whole coarse configuration. -/
theorem cur_offset_conditional_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (B : Set (Config N×(Fin N→Pos))) (hB : MeasurableSet B) :
    Measurable (fun Zh : Config N=>(Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∈B}) := by
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  let g := fun p : Config N×(Fin N→Pos)=>∏ i, ENNReal.ofReal (F.offDens N s (p.1 i) (p.2 i))
  have hgm : Measurable g := by
    unfold g
    apply Finset.measurable_prod
    intro i _
    have H : Measurable (fun p : Config N×(Fin N→Pos)=>(p.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm.comp H
  have he (Zh : Config N) : (Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∈B}=
      ∫⁻ ξ,B.indicator g (Zh,ξ) := by
    have hfin (i : Fin N) : ∫⁻ x,ENNReal.ofReal (F.offDens N s (Zh i) x)≠∞ :=
      op_lint_ne_top (μ:=volume) (g:=fun x=>ENNReal.ofReal (F.offDens N s (Zh i) x)) (hprob (Zh i)).measure_univ
    have hmul := op_pi_withDensity (N:=N) (volume:Measure Pos) (fun i x=>ENNReal.ofReal (F.offDens N s (Zh i) x))
      (fun i=>hm.comp (measurable_const.prodMk measurable_id)) hfin
    unfold Pred.offLaw
    have hBm : MeasurableSet {ξ : Fin N→Pos | (Zh,ξ)∈B} := (measurable_const.prodMk measurable_id) hB
    rw [hmul,←volume_pi,withDensity_apply _ hBm,←lintegral_indicator hBm]
    apply lintegral_congr
    intro ξ
    by_cases h : (Zh,ξ)∈B
    · rw [indicator_of_mem h,indicator_of_mem (show ξ∈{ξ | (Zh,ξ)∈B} from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show ξ∉{ξ | (Zh,ξ)∈B} from h)]
  simp_rw [he]
  exact (hgm.indicator hB).lintegral_prod_right'

/-- A joint failure bound of exp(-2 a p) suffices for the two-stage
confidence in the frozen OffGood statement. -/
theorem cur_offgood_from_average {F : Pred} {N : ℕ} (s a : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (B : Set (Config N×(Fin N→Pos))) (hB : MeasurableSet B)
    (Q : Config N→(Fin N→Pos)→Prop) (hQ : ∀ Zh ξ,(Zh,ξ)∉B→Q Zh ξ)
    (hmean : ∫⁻ Zh,(Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∈B}
      ∂(Measure.pi fun _ : Fin N=>F.hatLaw N s)≤ENNReal.ofReal (Real.exp (-2*a*likelihoodScale N))) :
    F.OffGood N s a Q := by
  let U := fun Zh : Config N=>(Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∈B}
  let δ := ENNReal.ofReal (Real.exp (-a*likelihoodScale N))
  have hδ : δ≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hδt : δ≠∞ := ENNReal.ofReal_ne_top
  have hUm : Measurable U := cur_offset_conditional_meas s P hP Bs T pad Cf cf hF hprob B hB
  let G := {Zh | U Zh≤δ}
  have hG : MeasurableSet G := measurableSet_le hUm measurable_const
  refine ⟨Bᶜ,hB.compl,fun x hx=>hQ x.1 x.2 hx,G,hG,?_,?_⟩
  · have hsub : Gᶜ⊆{Zh | δ≤U Zh} := by
      intro z hz
      change ¬ U z≤δ at hz
      exact le_of_lt (lt_of_not_ge hz)
    have he : ENNReal.ofReal (Real.exp (-2*a*likelihoodScale N))=δ*δ := by
      unfold δ
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      congr 2
      ring
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hUm.aemeasurable hδ hδt).trans ?_)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-2*a*likelihoodScale N))/δ := ENNReal.div_le_div_right hmean _
      _ = δ := by rw [he,ENNReal.mul_div_cancel_right hδ hδt]
  · intro Zh hZh
    change U Zh≤δ at hZh
    have he : {ξ | (Zh,ξ)∉Bᶜ}={ξ | (Zh,ξ)∈B} := by ext; simp
    rw [he]; exact hZh

end ChaosF.Proofs
