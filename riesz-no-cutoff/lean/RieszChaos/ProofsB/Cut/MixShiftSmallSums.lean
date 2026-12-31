module
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.NineSmall
public import RieszChaos.ProofsB.Mid.MidUniformE2Small
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set Filter
open scoped ENNReal Topology

theorem cut_mix_shift_small_meas (α : ℝ) (χ : ℝ → ℝ) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) {c B ν : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) :
    let U1 (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U2 (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    Measurable (Function.uncurry U1) ∧ Measurable (Function.uncurry U2) := by
  intro U1 U2
  have hB := hc.trans_le hcB
  have hχm (a : ℝ) (ha : 0<a) : Measurable (fun w : Pos=>χ (‖w‖/a)) := by
    have hcont : Continuous (fun w : Pos=>‖w‖/a) := continuous_norm.div_const _
    exact (hχ.contDiffOn.continuousOn.comp_continuous hcont (fun w=>by change 0≤‖w‖/a; positivity)).measurable
  have hU1 : Measurable (Function.uncurry U1) :=
    ((hχm c hc).comp (measurable_fst.fst.sub measurable_snd.fst)).smul
      ((pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst))
  have hU2 : Measurable (Function.uncurry U2) :=
    ((hχm ν hν).comp (measurable_fst.snd.sub measurable_snd.snd)).smul
      (((rk_regKernel_contDiff hα.1 hχ hc).continuous.sub (rk_regKernel_contDiff hα.1 hχ hB).continuous).measurable.comp
        (measurable_fst.fst.sub measurable_snd.fst))
  exact ⟨hU1,hU2⟩

set_option maxHeartbeats 700000 in
theorem cut_mix_shift_small_sums (Lw : CutTrial)
    (hm : CutMixture Lw.α Lw.T Lw.g Lw.flow.Φ Lw.F) {d : ℝ}
    (hα2 : Lw.α ≤ 2) (hd : 0 ≤ d) (hdα : d ≤ 2-Lw.α) :
    ∃ C₁ C₂ : ℝ,0≤C₁ ∧ 0≤C₂ ∧ ∀ s∈Icc 0 Lw.T,∀ L : ℝ,0<L→L≤1→
    ∀ c B ν : ℝ,0<c→c≤B→B≤1→0<ν→∀ N : ℕ,0<N→
    let A := n2A Lw.α (Lw.F N) Lw.χ B c ν L s Lw.flow.Φ
    let μ := vlasovMeasure (Lw.F N) s
    let U1 (i k : Phase) := Lw.χ (‖i.1-k.1‖/c)•rieszKernel Lw.α (i.1-k.1)
    let U2 (i k : Phase) := Lw.χ (‖i.2-k.2‖/ν)•midAnnulusSpace Lw.α Lw.χ c B (i.1-k.1)
    ∀ g : Phase→Phase→(Pos→L[ℝ]ℝ),Measurable (Function.uncurry g)→∀ D : ℝ≥0∞,
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ≤D)→
    let V (U : Phase→Phase→Pos) (i j k : Phase) := g i j (U i k)
    let V' (U : Phase→Phase→Pos) (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    let Bnd (C : ℝ≥0∞) (W : Phase→Phase→Phase→ℝ) := ∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>W (Z i) (Z j) (Z k))| ∂(Measure.pi fun _ : Fin N=>μ)≤C
    let R1 := (N:ℝ≥0∞)*D*ENNReal.ofReal (C₁*c^(1+d))
    let R2 := (N:ℝ≥0∞)*D*ENNReal.ofReal (C₂*(shellJ B (c/2):ℝ)*ν^3*B^(1+d))
    Bnd R1 (V U1) ∧ Bnd R2 (V U2) ∧ Bnd (2*R1) (V' U1) ∧ Bnd (2*R2) (V' U2) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,H⟩ := cut_nine_small_rows Lw hα2 hd hdα
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro s hs L hL hL1 c B ν hc hcB hB1 hν N hN A μ U1 U2 g hgm D hD V V' Bnd R1 R2
  let _ : IsProbabilityMeasure μ := Lw.prob N hN s (profileTimeInterval_subset hs)
  have hAm := cut_mix_shift_A_meas Lw hm hN hc hcB hν hL.le hL1 hs
  obtain ⟨hU1,hU2⟩ := cut_mix_shift_small_meas _ _ Lw.hα Lw.hχ hc hcB hν
  have hgen (U : Phase→Phase→Pos) (hUm : Measurable (Function.uncurry U))
      (R : ℝ≥0∞) (hR : ∀ i,∫⁻ k,ENNReal.ofReal ‖U i k‖ ∂μ≤R) :
      Bnd ((N:ℝ≥0∞)*D*R) (V U) ∧ Bnd (2*((N:ℝ≥0∞)*D*R)) (V' U) := by
    let G (i j k : Phase) := ENNReal.ofReal ‖g i j‖
    let Q (i k : Phase) := ENNReal.ofReal ‖U i k‖
    have hGm : Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) :=
      (hgm.comp (measurable_fst.prodMk measurable_snd.fst)).norm.ennreal_ofReal
    have hQm : Measurable (Function.uncurry Q) := hUm.norm.ennreal_ofReal
    have hVm : Measurable (fun q : Phase×Phase×Phase=>V U q.1 q.2.1 q.2.2) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp
        ((hgm.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (hUm.comp (measurable_fst.prodMk measurable_snd.snd)))
    have hdom (i j k : Phase) : ENNReal.ofReal |V U i j k|≤G i j k*Q i k :=
      (ENNReal.ofReal_le_ofReal ((g i j).le_opNorm (U i k))).trans_eq (ENNReal.ofReal_mul (norm_nonneg _))
    constructor
    · exact (mid_N8_dominated_triple_sum hN (V U) G Q hVm hGm hQm hdom D R (fun i k=>hD i) hR).trans_eq (by rw [mul_assoc])
    · exact (mid_N8_small_mutual_sum hN A U g hAm hUm hgm D R hD hR).trans_eq (by ac_rfl)
  have H1 := hgen U1 hU1 _ (fun i=>(H N hN s hs c B ν hc hcB hB1 hν i).1)
  have H2 := hgen U2 hU2 _ (fun i=>(H N hN s hs c B ν hc hcB hB1 hν i).2)
  exact ⟨H1.1,H2.1,H1.2,H2.2⟩
end RieszChaos.ProofsB
