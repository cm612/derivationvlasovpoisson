module

public import RieszChaos.ProofsB.Cut.DiscardCutoffFirst

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

theorem cut_discard_score_mean_of_centring (D : CutTrial) (N : ℕ)
    (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T) (hR₁ : 2 * signRstar D.row N ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hL' : ∀ z, ‖D.a N s z‖ ≤ L)
    (hcentre : ∀ {G : Pos → Pos}, Measurable G →
      Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ))) →
      ∫ z : Phase, ⟪D.a N s z,G z.1⟫_ℝ ∂vlasovMeasure (D.F N) s = 0)
    {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hd : ∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z))
    {C : ℝ} (hC : 0 ≤ C) (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C) :
    let μ := vlasovMeasure (D.F N) s
    ∫ z, (∫ w, cut_discard_outer D N s z w ∂μ) ∂μ = 0 := by
  intro μ
  let R := signRstar D.row N
  let d := (D.row.d : ℝ)
  let j := fun x : Pos => D.χ (‖x‖/R) • rieszKernel D.α x
  let H := fun z w : Phase => ⟪D.a N s z, j (position z - position w)⟫_ℝ
  have hs' := profileTimeInterval_subset hs
  have hRp : 0 < R := signRstar_pos D.row hN
  have hχm : Measurable (fun x : Pos => D.χ (‖x‖/R)) := by
    apply Continuous.measurable
    exact D.hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _)
      (fun x => div_nonneg (norm_nonneg x) hRp.le)
  have hjm : Measurable j := hχm.smul (RieszChaos.Proofs.pr_rieszKernel_measurable _)
  have hjodd (x : Pos) : j (-x) = -j x := by simp [j, rieszKernel_neg, smul_neg]
  have hjb (x : Pos) : ‖j x‖ ≤ ‖rieszKernel D.α x‖ := by
    have hc := div_nonneg (norm_nonneg x) hRp.le
    rw [show ‖j x‖ = ‖D.χ (‖x‖/R)‖ * ‖rieszKernel D.α x‖ from norm_smul _ _,
      Real.norm_of_nonneg (D.hχ.nonneg hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.hχ.le_one hc)
  have ha : Measurable (D.a N s) := by
    have hh := (cut_triple_symbol_continuous D N hN).comp
      ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
    change Continuous (D.a N (flowClamp D.T s)) at hh
    rw [flowClamp_eq_of_mem hs'] at hh
    exact hh.measurable
  have hHm : Measurable (Function.uncurry H) :=
    (ha.comp measurable_fst).inner (hjm.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with hh | hh <;> norm_num [hh, scalesRowSubcritical, scalesRowCoulomb]
  have hHR (z w : Phase) : ENNReal.ofReal |H z w| ≤
      ENNReal.ofReal L * cut_tree_radial R d (position z - position w) := by
    let y := position z - position w
    by_cases hy : y ∈ Metric.ball (0 : Pos) (2 * R)
    · have hn : ‖y‖ < 2 * R := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      have hk : ‖rieszKernel D.α y‖ ≤ ‖y‖^(-2+d) := by
        by_cases hz : y = 0
        · simp only [hz, rieszKernel_zero, norm_zero]
          exact Real.rpow_nonneg le_rfl _
        · rw [norm_rieszKernel D.α hz]
          exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz)
            (hn.le.trans hR₁) (by dsimp [d]; linarith [D.hd])
      unfold cut_tree_radial
      rw [indicator_of_mem hy, ← ENNReal.ofReal_mul hL]
      apply ENNReal.ofReal_le_ofReal
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hL' z) ((hjb y).trans hk) (norm_nonneg _) hL)
    · have hn : 2 * R ≤ ‖y‖ := le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
      have hjz : j y = 0 := by
        unfold j
        rw [D.hχ.eq_zero _ ((le_div_iff₀ hRp).2 hn), zero_smul]
      change ENNReal.ofReal |⟪D.a N s z, j y⟫_ℝ| ≤ _
      simp [hjz]
  have hrow := cut_discard_bounded_row D N s hN hs hW hd hRp hL hC hWint hHR
  let B := (L * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C) * R^(1+d)
  have hB : 0 ≤ B := by unfold B; positivity
  have hHp : Integrable (Function.uncurry H) (μ.prod μ) :=
    (cut_discard_pair_of_row_lintegral (μ := μ) hHm hB hrow).1
  have hzero (w : Phase) : (∫ z, H z w ∂μ) = 0 := by
    let G := fun x => j (x - position w)
    have hGm : Measurable G := hjm.comp (measurable_id.sub_const _)
    have hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖)^(-(4:ℝ))) := by
      refine (RieszChaos.Proofs.pr_kernel_weight_integrable D.hα (position w)).mono'
        (hGm.norm.mul ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
      exact mul_le_mul_of_nonneg_right (hjb _) (Real.rpow_nonneg (by positivity) _)
    exact hcentre hGm hG
  have heq (z w : Phase) : cut_discard_outer D N s z w = H z w + H w z := by
    dsimp [H]
    rw [show position w - position z = -(position z - position w) by abel,
      hjodd, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    unfold cut_discard_outer symbolKernel j
    rw [real_inner_smul_right]
  have hswap : Integrable (fun p : Phase × Phase => H p.2 p.1) (μ.prod μ) := hHp.swap
  have hprod : Integrable (fun p : Phase × Phase => cut_discard_outer D N s p.1 p.2) (μ.prod μ) := by
    simp_rw [heq]
    exact hHp.add hswap
  rw [← integral_prod _ hprod]
  simp_rw [heq]
  have hsum : (∫ p : Phase × Phase, H p.1 p.2 + H p.2 p.1 ∂(μ.prod μ)) =
      (∫ p : Phase × Phase, H p.1 p.2 ∂(μ.prod μ)) +
      ∫ p : Phase × Phase, H p.2 p.1 ∂(μ.prod μ) := integral_add hHp hswap
  have hleft : (∫ p : Phase × Phase, H p.1 p.2 ∂(μ.prod μ)) =
      ∫ w, ∫ z, H z w ∂μ ∂μ := integral_prod_symm _ hHp
  have hright : (∫ p : Phase × Phase, H p.2 p.1 ∂(μ.prod μ)) =
      ∫ w, ∫ z, H z w ∂μ ∂μ := integral_prod _ hswap
  rw [hsum,hleft,hright]
  simp_rw [hzero, integral_zero, add_zero]


theorem cut_discard_score_mean (D : CutTrial) (hD : cut_is_score D) (N : ℕ)
    (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T) (hR₁ : 2 * signRstar D.row N ≤ 1)
    {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hd : ∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z))
    {C : ℝ} (hC : 0 ≤ C) (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C) :
    let μ := vlasovMeasure (D.F N) s
    ∫ z, (∫ w, cut_discard_outer D N s z w ∂μ) ∂μ = 0 := by
  obtain ⟨L,hL,hLb⟩ := hD.1.toBaseProfile.score_boundedLipschitz.bounded
  refine cut_discard_score_mean_of_centring D N hN s hs hR₁ hL ?_ ?_ hW hd hC hWint
  · intro z
    rw [hD.2.2 N]
    exact hLb s (profileTimeInterval_subset hs) z
  · intro G hGm hG
    rw [hD.2.1 N,hD.2.2 N]
    exact RieszChaos.Proofs.pr_velocity_centring hD.1.toBaseProfile.toC2
      (profileTimeInterval_subset hs) hGm hG

end RieszChaos.ProofsB
