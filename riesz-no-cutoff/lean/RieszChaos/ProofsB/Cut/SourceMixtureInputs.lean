module

public import RieszChaos.ProofsB.Cut.SourceCases

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- A transported mixture needs a phase weight with bounded second
norm and a uniform velocity envelope after weighting the density. -/
def cut_source_mixture_envelope : Prop := ∀ D : CutTrial,
  CutMixture D.α D.T D.g D.flow.Φ D.F → (∀ N, D.a N = velocityScore (D.F N)) →
  ∃ (M C G : ℝ) (W : Pos → ℝ≥0∞), 0 ≤ M ∧ 0 ≤ C ∧ 0 ≤ G ∧ Measurable W ∧
    (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C ∧
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let μ := vlasovMeasure (D.F N) s
      ∃ g : Phase → ℝ, Measurable g ∧ (∀ z, 1 ≤ g z) ∧
        (∀ z, 0 ≤ D.F N s z) ∧
        (∀ z, ENNReal.ofReal (D.F N s z * g z ^ 2) ≤ W (velocity z)) ∧
        (∀ z w, ‖D.a N s z - D.a N s w‖ ≤ (M * (N : ℝ)^((1:ℝ)/200)) * g z * g w) ∧
        MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ ENNReal.ofReal G

set_option maxHeartbeats 650000 in
theorem cut_source_of_mixture_envelope (h : cut_source_mixture_envelope) : cut_E8source := by
  apply cut_source_mixture_cases.mpr
  intro D hm ha
  obtain ⟨M,C,G,W,hM,hC,hG,hW,hWint,H⟩ := h D hm ha
  let d := (D.row.d : ℝ)
  let A := M * Real.sqrt ((4 * Real.pi / (1-2*d)) * C) * G
  let B := M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C * G
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h,scalesRowSubcritical,scalesRowCoulomb]
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h,scalesRowSubcritical,scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar,lengthScale,Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨A+7*B,by positivity,?_⟩
  filter_upwards [H,hsmall,eventually_ge_atTop (1 : ℕ)] with N H hR hN
  intro s hs Q
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  obtain ⟨g,hg,hg₀,hf₀,hd,hM',hg₂,hGn⟩ := H s hs
  have hs' := profileTimeInterval_subset hs
  have hmeas : Measurable (D.a N s) := by
    have hh := (cut_triple_symbol_continuous D N hN).comp
      ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
    change Continuous (D.a N (flowClamp D.T s)) at hh
    rw [flowClamp_eq_of_mem hs'] at hh
    exact hh.measurable
  have h2R : 2*signRstar D.row N ≤ 1 := by linarith [show signRstar D.row N ≤ 1/2 from hR]
  let p := (N : ℝ)^((1:ℝ)/200)
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨hQ,hrow,hQ₂,hQA,hJ₂,hJB⟩ := cut_source_weighted_kernel D N s hN hs h2R hg hg₀ hW
    hf₀ hd (mul_nonneg hM hp) hC hG hWint hmeas hM' hg₂ hGn
  have ha₀ : 0 ≤ signA D.row N^(-1/2+d) := Real.rpow_nonneg (signA_pos D.row hN).le _
  have hr₀ : 0 ≤ signRstar D.row N^(1+d) := Real.rpow_nonneg (signRstar_pos D.row hN).le _
  have hQa : eLpNorm (Function.uncurry (cut_Q D N s)) 2 (μ.prod μ) ≤
      ENNReal.ofReal (A * p * signA D.row N ^(-1/2+d)) := by
    refine hQA.trans_eq ?_
    congr 1
    dsimp [A,p,d]
    ring
  have hJb : eLpNorm (fun z => ∫ w, cut_Q D N s z w ∂μ) 2 μ ≤
      ENNReal.ofReal (B * p * signRstar D.row N ^(1+d)) := by
    refine hJB.trans_eq ?_
    congr 1
    dsimp [B,p,d]
    ring
  obtain ⟨hM₂,hM₂b⟩ := cut_source_pair_of_raw_norms (μ := μ) (cut_source_kernel_symm D N s)
    hQ hrow hQ₂ (mul_nonneg (mul_nonneg hA hp) ha₀) (mul_nonneg (mul_nonneg hB hp) hr₀)
    hQa hJ₂ hJb hN
  rw [productLaw_eq_pi]
  refine ⟨hM₂,hM₂b.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have ⟨hR₁,ha₁⟩ := cut_source_scale_slack D.row D.hrow hN
  have ha₂ := mul_le_mul_of_nonneg_left ha₁ hA
  have hR₂ := mul_le_mul_of_nonneg_left hR₁ (show 0 ≤ 7*B by positivity)
  linarith [ha₂,hR₂]

end RieszChaos.ProofsB
