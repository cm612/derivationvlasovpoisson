module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.ProofsCentring
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S10.S10RowWbp`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma wbpKPair_pair_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) {N : ℕ}
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) := by
  have hC2 : GPack α T f lawN lawD := hbase
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hs
  have hmeas : Measurable (Function.uncurry (wbpKPair α)) :=
    measurable_wbpKPair_uncurry α
  have hK0 : ∀ z z' : Phase, 0 ≤ wbpKPair α z z' := fun z z' => norm_nonneg _
  have hfixD : ∀ z : Phase, Integrable (fun z' : Phase => wbpKPair α z z') (vlasovMeasure lawD s) := by
    intro z
    have hvol : Integrable (fun z' : Phase =>
        lawD s z' • rieszKernel α (position z - z'.1)) volume :=
      pr_riesz_integrable_law hα hC2 hs (position z)
    have hv : Integrable (fun z' : Phase =>
        rieszKernel α (position z - position z')) (vlasovMeasure lawD s) := by
      rw [RieszChaos.Proofs.pr_vlasov_integrable_gen hC2 hs
        (fun z' : Phase => rieszKernel α (position z - position z'))]
      simpa only [position] using hvol
    exact hv.norm
  have hfixN : ∀ z : Phase,
      Integrable (fun z' : Phase => wbpKPair α z z') (vlasovMeasure (lawN N) s) :=
    fun z => (hbase.integral_lawN_le N hs (g := fun z' => wbpKPair α z z') (hK0 z) (hfixD z)).1
  obtain ⟨J, hJ0, hJ⟩ := exists_uniform_integral_norm_rieszKernel_le_gen hbase hα hα2
  have hOutN : ∀ z : Phase,
      (∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂(vlasovMeasure (lawN N) s)) ≤ J := by
    intro z
    have h1 := (hbase.integral_lawN_le N hs
      (g := fun z' => ‖Function.uncurry (wbpKPair α) (z, z')‖)
      (fun z' => norm_nonneg _) (hfixD z).norm).2
    have hEq : (∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂(vlasovMeasure lawD s))
        = ∫ z' : Phase, ‖rieszKernel α (position z - position z')‖ ∂(vlasovMeasure lawD s) := by
      apply integral_congr_ae
      filter_upwards with z'
      simp only [Function.uncurry, wbpKPair, Real.norm_of_nonneg (norm_nonneg _)]
    have hD : (∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂(vlasovMeasure lawD s)) ≤ J := by
      rw [hEq]
      exact hJ s hs (position z)
    exact h1.trans hD
  have hOut_sm : StronglyMeasurable
      (fun z : Phase => ∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂(vlasovMeasure (lawN N) s)) :=
    hmeas.stronglyMeasurable.norm.integral_prod_right'
  have hOut_int : Integrable
      (fun z : Phase => ∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂(vlasovMeasure (lawN N) s))
      (vlasovMeasure (lawN N) s) := by
    refine Integrable.of_bound hOut_sm.aestronglyMeasurable J
      (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ ∫ z' : Phase, ‖Function.uncurry (wbpKPair α) (z, z')‖ ∂(vlasovMeasure (lawN N) s) :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hOutN z
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall hfixN, hOut_int⟩

lemma exists_uniform_wbpKPair_pair_integral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ N : ℕ,
      (∫ z : Phase, ∫ z' : Phase, wbpKPair α z z'
        ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s)) ≤ C := by
  obtain ⟨J, hJ0, hJ⟩ := exists_uniform_integral_norm_rieszKernel_le_gen hbase hα hα2
  refine ⟨J, hJ0, fun s hs N => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hs
  have hC2 : GPack α T f lawN lawD := hbase
  have hKint := wbpKPair_pair_integrable_gen hbase hα hα2 (N := N) hs
  have hK0 : ∀ z z' : Phase, 0 ≤ wbpKPair α z z' := fun z z' => norm_nonneg _
  have hinner : ∀ z : Phase,
      (∫ z' : Phase, wbpKPair α z z' ∂(vlasovMeasure (lawN N) s)) ≤ J := by
    intro z
    have hfixD : Integrable (fun z' : Phase => wbpKPair α z z') (vlasovMeasure lawD s) := by
      have hvol : Integrable (fun z' : Phase =>
          lawD s z' • rieszKernel α (position z - z'.1)) volume :=
        pr_riesz_integrable_law hα hC2 hs (position z)
      have hv : Integrable (fun z' : Phase =>
          rieszKernel α (position z - position z')) (vlasovMeasure lawD s) := by
        rw [RieszChaos.Proofs.pr_vlasov_integrable_gen hC2 hs
          (fun z' : Phase => rieszKernel α (position z - position z'))]
        simpa only [position] using hvol
      exact hv.norm
    have h1 := (hbase.integral_lawN_le N hs (g := fun z' => wbpKPair α z z') (hK0 z) hfixD).2
    have hD : (∫ z' : Phase, wbpKPair α z z' ∂(vlasovMeasure lawD s)) ≤ J :=
      hJ s hs (position z)
    exact h1.trans hD
  have hOut_int : Integrable (fun z : Phase => ∫ z' : Phase, wbpKPair α z z' ∂(vlasovMeasure (lawN N) s))
      (vlasovMeasure (lawN N) s) :=
    hKint.integral_prod_left
  calc ∫ z : Phase, ∫ z' : Phase, wbpKPair α z z' ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s)
      ≤ ∫ _z : Phase, J ∂(vlasovMeasure (lawN N) s) :=
        integral_mono hOut_int (integrable_const J) hinner
    _ = J := by simp

lemma wbpQPair_pair_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (Function.uncurry (wbpQPair α χ row N lval))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) := by
  let μ := vlasovMeasure (lawN N) s
  have hKint := wbpKPair_pair_integrable_gen hbase hα hα2 (N := N) hs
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

lemma wbpQPair_pair_integral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {C : ℝ}
    (hclose : ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure (lawN N) s) ≤
        C * lval ^ (1 + (row.d : ℝ))) :
    (∫ z : Phase, ∫ z' : Phase, wbpQPair α χ row N lval z z'
        ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s)) ≤
      C * lval ^ (1 + (row.d : ℝ)) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hs
  let μ := vlasovMeasure (lawN N) s
  have hAint := wbpQPair_pair_integrable_gen hbase hχ hrow hα hα2 hN hl hlh hs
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

lemma integrable_wbp_components_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {k : Fin N}
    (hk : k ∈ predictionIndexSet i j) :
    Integrable (fun Z : Config N =>
      ∑ p ∈ (predictionIndexSet i j).erase k,
        wbpQPair α χ row N (signBPrime row N) (Z k) (Z p))
      (Measure.pi fun _ : Fin N => vlasovMeasure (lawN N) s)
    ∧ Integrable (fun Z : Config N =>
        wbpKPair α (Z k) (Z i))
      (Measure.pi fun _ : Fin N => vlasovMeasure (lawN N) s) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hs
  let μ := vlasovMeasure (lawN N) s
  let lval := signBPrime row N
  have hl : 0 < lval := signBPrime_pos' row hN
  have hle_b := signBPrime_le_signB_le_signH row hrow hN
  have hlh : lval ≤ signH row N := hle_b.1.trans hle_b.2
  have hQint := wbpQPair_pair_integrable_gen hbase hχ hrow hα hα2 hN hl hlh hs
  have hKint := wbpKPair_pair_integrable_gen hbase hα hα2 (N := N) hs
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

lemma integrable_wbp_noJ_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {k : Fin N}
    (hk : k ∈ predictionIndexSet i j) :
    Integrable (fun Z : Config N =>
      predictionWNoJ α χ row N (signBPrime row N) i j k Z)
      (productLaw (lawN N) s N) := by
  classical
  let μ := vlasovMeasure (lawN N) s
  let lval := signBPrime row N
  have hcomp := integrable_wbp_components_gen hbase hχ hrow hα hα2 hN i j hs hk
  have hsum_int := hcomp.1.add hcomp.2
  have hmain_int : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) *
        ((∑ p ∈ (predictionIndexSet i j).erase k,
            wbpQPair α χ row N lval (Z k) (Z p)) +
          wbpKPair α (Z k) (Z i)))
      (Measure.pi fun _ : Fin N => μ) := hsum_int.const_mul (1 / (N : ℝ))
  rw [productLaw_eq_pi_gen (lawN := lawN)]
  refine hmain_int.congr (Filter.Eventually.of_forall fun Z => ?_)
  simp only [predictionWNoJ, wbpQPair, wbpKPair, lval]

lemma S10RowInputs_int_wbp_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (i j : Fin N) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z))
      (productLaw (lawN N) s N) := by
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
        (productLaw (lawN N) s N) :=
    fun k hk => integrable_wbp_noJ_gen hbase hχ hrow hα hα2 hN i j hs hk
  have hsum_int : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * ∑ k ∈ I,
        predictionWNoJ α χ row N (signBPrime row N) i j k Z)
      (productLaw (lawN N) s N) := by
    have hsum : Integrable (fun Z : Config N =>
        ∑ k ∈ I, predictionWNoJ α χ row N (signBPrime row N) i j k Z)
        (productLaw (lawN N) s N) := integrable_finset_sum' I hterm_int
    exact hsum.const_mul (1 / (N : ℝ))
  change Integrable (fun Z : Config N =>
    predictionRowMean I (fun k =>
      predictionWNoJ α χ row N (signBPrime row N) i j k Z))
    (productLaw (lawN N) s N)
  exact hsum_int

end RieszChaos.ProofsB.S10
