module
public import RieszChaos.ProofsB.Cut.SymE1HintRows
public import RieszChaos.ProofsB.Cut.SubMixtureHintCenter
public import RieszChaos.ProofsB.Cut.SubMixtureHintAverage
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

set_option maxHeartbeats 640000 in
theorem cut_sym_hint_meas (D : CutTrial) (R : ℕ → ℝ) (H : cut_sym_data D R)
    (β : ℝ → Phase → Phase → ℝ) {l s : ℝ} (hl : 0 < l) (hs : s ∈ Icc 0 D.T)
    (hreg : CutParam (fun t (q : Phase × Phase) => β (micClamp D.T t) q.1 q.2))
    (B : ℝ) (HB : ∀ t z w, ‖β (micClamp D.T t) z w‖ ≤ B)
    (hcenter : ∀ t ∈ profileTimeInterval D.T, Measurable (Function.uncurry (β t)) ∧
      IsSeparatelyCentred (vlasovMeasure D.g t) (β t))
    (hcomm : ∀ t z w, β t z w = β t w z) :
    let J (z w : Phase) := ∫ u in (0:ℝ)..l, β (micClamp D.T (s+u))
      (D.flow.Φ (micClamp D.T (s+u)) s z) (D.flow.Φ (micClamp D.T (s+u)) s w)
    Measurable (Function.uncurry J) ∧ IsSeparatelyCentred (vlasovMeasure D.g s) J := by
  intro J
  let μ := vlasovMeasure D.g s
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := H.base.isProbabilityMeasure_vlasovMeasure H.frame hs'
  let τ := (volume : Measure ℝ).restrict (Ioc 0 l)
  let _ : IsFiniteMeasure τ := ⟨by dsimp [τ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let t (p : (Phase×Phase)×ℝ) := micClamp D.T (s+p.2)
  let a (p : (Phase×Phase)×ℝ) := D.flow.Φ (t p) s p.1.1
  let b (p : (Phase×Phase)×ℝ) := D.flow.Φ (t p) s p.1.2
  let F (p : (Phase×Phase)×ℝ) := β (t p) (a p) (b p)
  have ht : Continuous t := (micClamp_continuous D.T).comp (continuous_const.add continuous_snd)
  have hΦ := (cut_path_flow_all D).continuous
  have ha : Continuous a := hΦ.comp (ht.prodMk (continuous_const.prodMk continuous_fst.fst))
  have hb : Continuous b := hΦ.comp (ht.prodMk (continuous_const.prodMk continuous_fst.snd))
  have hF : Continuous F := hreg.cont.comp ((continuous_const.add continuous_snd).prodMk (ha.prodMk hb) :
    Continuous (fun p : (Phase × Phase) × ℝ => (s+p.2,a p,b p)))
  have hJ : Continuous (Function.uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : Phase × Phase) u => F (p,u)) hF 0 l
  have hfub (i : Phase) : Integrable (fun p : Phase × ℝ => F ((i,p.1),p.2)) (μ.prod τ) := by
    have hm := hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
      Continuous (fun p : Phase × ℝ => ((i,p.1),p.2)))
    exact (integrable_const B).mono' hm.aestronglyMeasurable
      (ae_of_all _ (fun p => HB (s+p.2) (a ((i,p.1),p.2)) (b ((i,p.1),p.2))))
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  have hpres (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      MeasurePreserving (D.flow.Φ t s) μ (vlasovMeasure D.g t) := by
    have H' := (H.frame.pushes_measure t ht).comp (H.frame.pushes_measure_backward s hs')
    have he : (D.flow.Φ t 0) ∘ (D.flow.Φ 0 s) = D.flow.Φ t s :=
      funext fun x => H.frame.characteristics.composition t ht 0 h0 s hs' x
    rwa [he] at H'
  have hcent : IsSeparatelyCentred μ J :=
    cut_sub_hint_center_generic (q:=β) D.hT hl hpres
      (fun t ht => (hcenter t ht).2)
      (fun t ht => (hcenter t ht).1)
      (fun t _ => hcomm t) hfub
  exact ⟨hJ.measurable,hcent⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 730000 in
theorem cut_sym_hint_actual (D : CutTrial) (R : ℕ → ℝ) (H : cut_sym_data D R)
    (hcenter : ∀ N : ℕ,∀ {r t : ℝ},0<r→t∈profileTimeInterval D.T→
      Measurable (Function.uncurry (cut_sym_Q D R N r t)) ∧
      IsSeparatelyCentred (vlasovMeasure D.g t) (cut_sym_Q D R N r t))
    {η : ℝ} (hη : 0 < η) :
    ∃ L > 0, L ≤ (1:ℝ) ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ r l s : ℝ, 0 < r → r ≤ l → l ≤ L → s ∈ Icc 0 D.T →
      let V := pairKernelAverage (N := N) (fun z w => l⁻¹*cut_sym_hint D R N r l s z w)
      Integrable V (productLaw D.g s N) ∧
      configL1Norm D.g s V ≤ C*(N:ℝ)^η*l^(-(1/2:ℝ)) := by
  obtain ⟨L,hL,hL₁,C,hC,HC⟩ := cut_sym_hint_rows D R H hη
  refine ⟨L,hL,hL₁,C,hC,?_⟩
  filter_upwards [HC] with N hc r l s hr hrl hl hs V
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := H.base.isProbabilityMeasure_vlasovMeasure H.frame
    (profileTimeInterval_subset hs)
  let J := cut_sym_hint D R N r l s
  obtain ⟨hβ,B,D₀,hB,hD₀,HB⟩ := cut_sym_Q_reg D R H N hr
  obtain ⟨hJ,hcent⟩ := cut_sym_hint_meas D R H (cut_sym_Q D R N r) (hr.trans_le hrl) hs
    hβ B (fun t z w => (HB t (z,w)).1) (fun t ht => hcenter N hr ht)
    (cut_sym_Q_comm D R N r)
  have hr0 : r^(2*(0:ℝ)) = 1 := by norm_num
  have hsq := hc r l s hr hrl hl hs
  have hsq' (x : Phase) :
      (∫⁻ y, ENNReal.ofReal ((J x y)^2) ∂μ) ≤ ENNReal.ofReal ((C*(N:ℝ)^η)^2*l*r^(2*(0:ℝ))) := by
    simpa only [hr0,mul_one] using hsq x
  have H' := cut_sub_hint_average (H:=J) (N:=N) hJ hcent (hr.trans_le hrl) hr
    (by positivity : 0 ≤ C*(N:ℝ)^η) hsq'
  simp only [Real.rpow_zero,mul_one] at H'
  exact H'

end RieszChaos.ProofsB
