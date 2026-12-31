module
public import RieszChaos.ProofsB.Cut.NineSmall
public import RieszChaos.ProofsB.Mid.MidIndependentBoundActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 790000 in
theorem cut_nine_small_real (L : CutTrial) {d : ℝ}
    (hα2 : L.α ≤ 2) (hd : 0 ≤ d) (hdα : d ≤ 2-L.α) :
    ∃ C₄ C₅ : ℝ,0  ≤  C₄ ∧ 0  ≤  C₅ ∧ ∀ s∈Icc 0 L.T,∀ c B ν : ℝ,0<c → c  ≤  B → B  ≤  1 → 0<ν → ∀ N : ℕ,0<N →
    let μ := vlasovMeasure (L.F N) s
    let U₁ (i k : Phase) := L.χ (‖i.1-k.1‖/c)•rieszKernel L.α (i.1-k.1)
    let U₂ (i k : Phase) := L.χ (‖i.2-k.2‖/ν)•midAnnulusSpace L.α L.χ c B (i.1-k.1)
    let ctr (U : Phase → Phase → Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    ∀ g : Phase → Phase → (Pos →L[ℝ]ℝ),Measurable (Function.uncurry g) → ∀ D : ℝ,0  ≤  D →
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ  ≤  ENNReal.ofReal D) →
    let V₁ := midForceTriple (N:=N) g (ctr U₁)
    let V₂ := midForceTriple (N:=N) g (ctr U₂)
    Integrable V₁ (productLaw (L.F N) s N) ∧ Integrable V₂ (productLaw (L.F N) s N) ∧
    (∫ X,|V₁ X| ∂(productLaw (L.F N) s N))  ≤  2*(N:ℝ)*D*(C₄*c^(1+d)) ∧
    (∫ X,|V₂ X| ∂(productLaw (L.F N) s N))  ≤  2*(N:ℝ)*D*(C₅*(shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by
  obtain ⟨C₄,C₅,hC₄,hC₅,H3⟩ := cut_nine_small_rows L hα2 hd hdα
  refine ⟨C₄,C₅,hC₄,hC₅,?_⟩
  intro s hs c B ν hc hcB hB1 hν N hN μ U₁ U₂ ctr g hgm' D hD hDr V₁ V₂
  haveI : IsProbabilityMeasure μ := L.prob N hN s (profileTimeInterval_subset hs)
  let law := productLaw (L.F N) s N
  have hB : 0<B := hc.trans_le hcB
  have hχm (a : ℝ) (ha : 0<a) : Measurable (fun w : Pos=>L.χ (‖w‖/a)) := by
    have hcont : Continuous (fun w : Pos=>‖w‖/a) := continuous_norm.div_const _
    exact (L.hχ.contDiffOn.continuousOn.comp_continuous hcont (fun w=>by change 0 ≤ ‖w‖/a; positivity)).measurable
  have hU1 : Measurable (Function.uncurry U₁) :=
    ((hχm c hc).comp (measurable_fst.fst.sub measurable_snd.fst)).smul
      ((pr_rieszKernel_measurable L.α).comp (measurable_fst.fst.sub measurable_snd.fst))
  have hU2 : Measurable (Function.uncurry U₂) :=
    ((hχm ν hν).comp (measurable_fst.snd.sub measurable_snd.snd)).smul
      (((rk_regKernel_contDiff L.hα.1 L.hχ hc).continuous.sub (rk_regKernel_contDiff L.hα.1 L.hχ hB).continuous).measurable.comp
        (measurable_fst.fst.sub measurable_snd.fst))
  have H := H3 N hN s hs c B ν hc hcB hB1 hν
  have hU1m := (mid_centered_L1_row (μ:=μ) U₁ hU1 _ ENNReal.ofReal_ne_top (fun i => (H i).1)).2.1
  have hU2m := (mid_centered_L1_row (μ:=μ) U₂ hU2 _ ENNReal.ofReal_ne_top (fun i => (H i).2)).2.1
  have HV₁ := mid_independent_centered_small_sum hN g U₁ hgm' hU1 _ _ ENNReal.ofReal_ne_top hDr (fun i => (H i).1)
  have HV₂ := mid_independent_centered_small_sum hN g U₂ hgm' hU2 _ _ ENNReal.ofReal_ne_top hDr (fun i => (H i).2)
  have HV₁' : (∫⁻ X,ENNReal.ofReal |V₁ X| ∂law)   ≤   ENNReal.ofReal (2*(N:ℝ)*D*(C₄*c^(1+d))) := HV₁.trans_eq (by
    rw [ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ)*D by positivity),ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ) by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)  ≤  2),ENNReal.ofReal_natCast]; norm_num)
  have HV₂' : (∫⁻ X,ENNReal.ofReal |V₂ X| ∂law)   ≤   ENNReal.ofReal (2*(N:ℝ)*D*(C₅*(shellJ B (c/2):ℝ)*ν^3*B^(1+d))) := HV₂.trans_eq (by
    rw [ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ)*D by positivity),ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ) by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)  ≤  2),ENNReal.ofReal_natCast]; norm_num)
  obtain ⟨hV₁,HV₁1⟩ := mid_integrable_L1_of_bound V₁ (mid_force_triple_measurable (N:=N) g (ctr U₁) hgm' hU1m).aestronglyMeasurable (by positivity) HV₁'
  obtain ⟨hV₂,HV₂1⟩ := mid_integrable_L1_of_bound V₂ (mid_force_triple_measurable (N:=N) g (ctr U₂) hgm' hU2m).aestronglyMeasurable (by positivity) HV₂'
  exact ⟨hV₁,hV₂,HV₁1,HV₂1⟩

end RieszChaos.ProofsB
