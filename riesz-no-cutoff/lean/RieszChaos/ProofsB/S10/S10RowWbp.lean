module

public import RieszChaos.ProofsB.S10.S10RowWbpAux
public import RieszChaos.ProofsB.S1.Pointwise

/-!
# S10: the expected mean row of `W^{b',-j}` (`S10RowInputs.Wbp_mean`)

This module proves the first remaining probabilistic row computation of
`eq:row` (TeX 1640--1674), namely the exact `S10RowInputs.Wbp_mean` field:
the expected mean row of `W^{b',-j}` is bounded by
`C N^η ((b')^{1+d} + N⁻¹)`, together with the integrability field
`S10RowInputs.int_wbp`.

The proof expands the mean row into pair integrals.  Pair terms with
`k ≠ p` are integrated using the product law and the conditional
`Q`-closeness `s2_conditional_Q_close_proved`; the bare-force terms
`|K_{ki}|/N` contribute the `N⁻¹` term via the uniform bound on
`∫∫ |K(x - x')| dμ dμ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## The pair kernels of `W^{b',-j}` -/

/-- The bare kernel pair `|K(x - x')|` on two phase points. -/
noncomputable def wbpKPair (α : ℝ) (z z' : Phase) : ℝ :=
  ‖rieszKernel α (position z - position z')‖

/-- The `Q`-closeness pair `|K(x - x') - Q_l(x - x', v - v')|`
on two phase points. -/
noncomputable def wbpQPair (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) (z z' : Phase) : ℝ :=
  ‖rieszKernel α (position z - position z') -
    predictionQ α χ row N lval (position z - position z')
      (velocity z - velocity z')‖

lemma measurable_position_sub :
    Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
  unfold position
  fun_prop

lemma measurable_velocity_sub :
    Measurable (fun p : Phase × Phase => velocity p.1 - velocity p.2) := by
  unfold velocity
  fun_prop

lemma measurable_wbpKPair_uncurry (α : ℝ) :
    Measurable (Function.uncurry (wbpKPair α)) := by
  have hpos := measurable_position_sub
  have h := ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
  change Measurable (fun p : Phase × Phase =>
    ‖rieszKernel α (position p.1 - position p.2)‖)
  exact h

lemma measurable_wbpQPair_uncurry (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (Function.uncurry (wbpQPair α χ row N lval)) := by
  have hpos := measurable_position_sub
  have hvel := measurable_velocity_sub
  have hKvec : Measurable (fun p : Phase × Phase =>
      rieszKernel α (position p.1 - position p.2)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos
  have hQvec : Measurable (fun p : Phase × Phase =>
      predictionQ α χ row N lval (position p.1 - position p.2)
        (velocity p.1 - velocity p.2)) := by
    have hpair : Measurable (fun p : Phase × Phase =>
        ((position p.1 - position p.2), (velocity p.1 - velocity p.2))) :=
      hpos.prodMk hvel
    have hq : Measurable (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2) :=
      measurable_predictionQ (α := α) hχ row N lval
    change Measurable ((fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2) ∘
      fun p : Phase × Phase =>
        ((position p.1 - position p.2), (velocity p.1 - velocity p.2)))
    exact Measurable.comp hq hpair
  have h := (hKvec.sub hQvec).norm
  change Measurable (fun p : Phase × Phase =>
    ‖rieszKernel α (position p.1 - position p.2) -
      predictionQ α χ row N lval (position p.1 - position p.2)
        (velocity p.1 - velocity p.2)‖)
  exact h

/-! ## Pair integrability and pair integral bounds -/

lemma wbpKPair_pair_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  let μ := vlasovMeasure f s
  have hC2 : C2Profile α T f := hbase.toC2
  have hmeas : Measurable (Function.uncurry (wbpKPair α)) :=
    measurable_wbpKPair_uncurry α
  have hfix : ∀ z : Phase, Integrable (fun z' : Phase => wbpKPair α z z') μ := by
    intro z
    have hvol : Integrable (fun z' : Phase =>
        f s z' • rieszKernel α (position z - z'.1)) volume :=
      RieszChaos.Proofs.pr_riesz_integrable hC2 hs (position z)
    have hv : Integrable (fun z' : Phase =>
        rieszKernel α (position z - position z')) μ := by
      rw [RieszChaos.Proofs.pr_vlasov_integrable hC2 hs
        (fun z' : Phase => rieszKernel α (position z - position z'))]
      simpa only [position] using hvol
    exact hv.norm
  obtain ⟨J, hJ0, hJ⟩ := exists_uniform_integral_norm_rieszKernel_le hbase hα hα2
  have hOut_bound : ∀ z : Phase,
      (∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂μ) ≤ J := by
    intro z
    have hEq : (∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂μ)
        = ∫ z' : Phase, ‖rieszKernel α (position z - position z')‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards with z'
      simp only [Function.uncurry, wbpKPair, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hEq]
    exact hJ s hs (position z)
  have hOut_sm : StronglyMeasurable
      (fun z : Phase => ∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂μ) :=
    hmeas.stronglyMeasurable.norm.integral_prod_right'
  have hOut_int : Integrable
      (fun z : Phase => ∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂μ) μ := by
    refine Integrable.of_bound hOut_sm.aestronglyMeasurable J
      (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ ∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂μ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hOut_bound z
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall hfix, hOut_int⟩

lemma exists_uniform_wbpKPair_pair_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      (∫ z : Phase, ∫ z' : Phase, wbpKPair α z z'
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤ C := by
  obtain ⟨J, hJ0, hJ⟩ := exists_uniform_integral_norm_rieszKernel_le hbase hα hα2
  refine ⟨J, hJ0, fun s hs => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  let μ := vlasovMeasure f s
  have hKint := wbpKPair_pair_integrable hbase hα hα2 hs
  have hOut_int : Integrable (fun z : Phase => ∫ z' : Phase, wbpKPair α z z' ∂μ) μ :=
    hKint.integral_prod_left
  calc ∫ z : Phase, ∫ z' : Phase, wbpKPair α z z' ∂μ ∂μ
      ≤ ∫ _z : Phase, J ∂μ := by
        refine integral_mono hOut_int (integrable_const J) fun z => ?_
        exact hJ s hs (position z)
    _ = J := by simp

lemma wbpQPair_pair_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (Function.uncurry (wbpQPair α χ row N lval))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  let μ := vlasovMeasure f s
  have hKint := wbpKPair_pair_integrable hbase hα hα2 hs
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨CQ, hCQ0, hQnorm⟩ := predictionQ_norm_le hα hχ row hd hN hl hlh
  have hmeas := measurable_wbpQPair_uncurry α hχ row N lval
  have hpt : ∀ p : Phase × Phase,
      ‖Function.uncurry (wbpQPair α χ row N lval) p‖ ≤
        (1 + CQ) * Function.uncurry (wbpKPair α) p := by
    intro p
    change ‖‖rieszKernel α (position p.1 - position p.2) -
        predictionQ α χ row N lval (position p.1 - position p.2)
          (velocity p.1 - velocity p.2)‖‖ ≤
      (1 + CQ) * wbpKPair α p.1 p.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    set Y : Pos := position p.1 - position p.2
    set W : Pos := velocity p.1 - velocity p.2
    have hle := norm_sub_le (rieszKernel α Y) (predictionQ α χ row N lval Y W)
    have hQ := hQnorm Y W
    have hKeq : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) :=
      RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) Y
    calc ‖rieszKernel α Y - predictionQ α χ row N lval Y W‖
        ≤ ‖rieszKernel α Y‖ + ‖predictionQ α χ row N lval Y W‖ := hle
      _ ≤ ‖rieszKernel α Y‖ + CQ * ‖Y‖ ^ (-α) := add_le_add le_rfl hQ
      _ = ‖rieszKernel α Y‖ + CQ * ‖rieszKernel α Y‖ := by rw [hKeq]
      _ = (1 + CQ) * ‖rieszKernel α Y‖ := by ring
      _ = (1 + CQ) * wbpKPair α p.1 p.2 := rfl
  have hdom : Integrable (fun p : Phase × Phase =>
      (1 + CQ) * Function.uncurry (wbpKPair α) p) (μ.prod μ) :=
    hKint.const_mul (1 + CQ)
  exact hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hpt)

lemma wbpQPair_pair_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {C : ℝ}
    (hclose : ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f s) ≤
        C * lval ^ (1 + (row.d : ℝ))) :
    (∫ z : Phase, ∫ z' : Phase, wbpQPair α χ row N lval z z'
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤
      C * lval ^ (1 + (row.d : ℝ)) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  let μ := vlasovMeasure f s
  have hAint := wbpQPair_pair_integrable hbase hχ hrow hα hα2 hN hl hlh hs
  have hOut_int : Integrable
      (fun z : Phase => ∫ z' : Phase, wbpQPair α χ row N lval z z' ∂μ) μ :=
    hAint.integral_prod_left
  have hInner : ∀ z : Phase,
      (∫ z' : Phase, wbpQPair α χ row N lval z z' ∂μ) ≤
        C * lval ^ (1 + (row.d : ℝ)) := by
    intro z
    have hz := hclose z
    have hEq : (∫ z' : Phase, wbpQPair α χ row N lval z z' ∂μ)
        = ∫ z' : Phase, ‖predictionQ α χ row N lval (z.1 - z'.1) (z.2 - z'.2) -
            rieszKernel α (z.1 - z'.1)‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards with z'
      simp only [wbpQPair, position, velocity]
      rw [norm_sub_rev]
    rw [hEq]
    exact hz
  calc ∫ z : Phase, ∫ z' : Phase, wbpQPair α χ row N lval z z' ∂μ ∂μ
      ≤ ∫ _z : Phase, C * lval ^ (1 + (row.d : ℝ)) ∂μ := by
        refine integral_mono hOut_int (integrable_const _) fun z => hInner z
    _ = C * lval ^ (1 + (row.d : ℝ)) := by simp

lemma integrable_wbp_components
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {k : Fin N}
    (hk : k ∈ predictionIndexSet i j) :
    Integrable (fun Z : Config N =>
      ∑ p ∈ (predictionIndexSet i j).erase k,
        wbpQPair α χ row N (signBPrime row N) (Z k) (Z p))
      (Measure.pi fun _ : Fin N => vlasovMeasure f s)
    ∧ Integrable (fun Z : Config N =>
        wbpKPair α (Z k) (Z i))
      (Measure.pi fun _ : Fin N => vlasovMeasure f s) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  let μ := vlasovMeasure f s
  let lval := signBPrime row N
  have hl : 0 < lval := signBPrime_pos' row hN
  have hle_b := signBPrime_le_signB_le_signH row hrow hN
  have hlh : lval ≤ signH row N := hle_b.1.trans hle_b.2
  have hQint := wbpQPair_pair_integrable hbase hχ hrow hα hα2 hN hl hlh hs
  have hKint := wbpKPair_pair_integrable hbase hα hα2 hs
  have hk_i : k ≠ i := ((mem_predictionIndexSet).1 hk).1
  have hQterm : ∀ p ∈ (predictionIndexSet i j).erase k,
      Integrable (fun Z : Config N =>
        wbpQPair α χ row N lval (Z k) (Z p))
        (Measure.pi fun _ : Fin N => μ) := by
    intro p hp
    have hpk : p ≠ k := (Finset.mem_erase.mp hp).1
    exact integrable_pair_eval_of_integrable
      (measurable_wbpQPair_uncurry α hχ row N lval) hQint (Ne.symm hpk)
  refine ⟨integrable_finset_sum' _ hQterm, ?_⟩
  exact integrable_pair_eval_of_integrable
    (measurable_wbpKPair_uncurry α) hKint hk_i

lemma integrable_wbp_noJ
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {k : Fin N}
    (hk : k ∈ predictionIndexSet i j) :
    Integrable (fun Z : Config N =>
      predictionWNoJ α χ row N (signBPrime row N) i j k Z)
      (productLaw f s N) := by
  classical
  let μ := vlasovMeasure f s
  let lval := signBPrime row N
  have hcomp := integrable_wbp_components hbase hχ hrow hα hα2 hN i j hs hk
  have hsum_int := hcomp.1.add hcomp.2
  have hmain_int : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) *
        ((∑ p ∈ (predictionIndexSet i j).erase k,
            wbpQPair α χ row N lval (Z k) (Z p)) +
          wbpKPair α (Z k) (Z i)))
      (Measure.pi fun _ : Fin N => μ) := hsum_int.const_mul (1 / (N : ℝ))
  rw [productLaw_eq_pi]
  refine hmain_int.congr (Filter.Eventually.of_forall fun Z => ?_)
  simp only [predictionWNoJ, wbpQPair, wbpKPair, lval]

lemma S10RowInputs_int_wbp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (i j : Fin N) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z))
      (productLaw f s N) := by
  classical
  have hN : 1 ≤ N := by have := i.isLt; omega
  have hα2 : α ≤ 2 := by
    have hd0 : 0 ≤ (row.d : ℝ) := by
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    linarith
  let I := predictionIndexSet i j
  have hterm_int : ∀ k ∈ I,
      Integrable (fun Z : Config N =>
        predictionWNoJ α χ row N (signBPrime row N) i j k Z)
        (productLaw f s N) :=
    fun k hk => integrable_wbp_noJ hbase hχ hrow hα hα2 hN i j hs hk
  have hsum_int : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * ∑ k ∈ I,
        predictionWNoJ α χ row N (signBPrime row N) i j k Z)
      (productLaw f s N) := by
    have hsum : Integrable (fun Z : Config N =>
        ∑ k ∈ I, predictionWNoJ α χ row N (signBPrime row N) i j k Z)
        (productLaw f s N) := integrable_finset_sum' I hterm_int
    exact hsum.const_mul (1 / (N : ℝ))
  change Integrable (fun Z : Config N =>
    predictionRowMean I (fun k =>
      predictionWNoJ α χ row N (signBPrime row N) i j k Z))
    (productLaw f s N)
  exact hsum_int

end RieszChaos.ProofsB.S10
