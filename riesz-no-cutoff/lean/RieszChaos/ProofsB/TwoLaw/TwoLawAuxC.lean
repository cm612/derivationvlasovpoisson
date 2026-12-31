module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10

/-- The closeness of `Q` at one point `ξ`, proved for the dominating density `lawD` at the integral
bound `C`, holds for the sampling law `lawN N` with the same bound: the integrand is nonnegative and
integrable for `lawD`, and `lawN N ≤ lawD`. -/
lemma gaC_Q_close_lawN_pt {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {C : ℝ} (ξ : Phase)
    (hC : ∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
          ∂(vlasovMeasure lawD s) ≤ C) :
    ∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
          ∂(vlasovMeasure (lawN N) s) ≤ C := by
  have hC2 : GPack α T f lawN lawD := hbase
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨CQ, hCQ0, hQnorm⟩ := predictionQ_norm_le hα hχ row hd hN hl hlh
  have hfixD : Integrable (fun z : Phase => wbpKPair α ξ z) (vlasovMeasure lawD s) := by
    have hvol : Integrable (fun z' : Phase =>
        lawD s z' • rieszKernel α (position ξ - z'.1)) volume :=
      pr_riesz_integrable_law hα hC2 hs (position ξ)
    have hv : Integrable (fun z' : Phase =>
        rieszKernel α (position ξ - position z')) (vlasovMeasure lawD s) := by
      rw [RieszChaos.Proofs.pr_vlasov_integrable_gen hC2 hs
        (fun z' : Phase => rieszKernel α (position ξ - position z'))]
      simpa only [position] using hvol
    exact hv.norm
  have hmeasQ : Measurable (fun z : Phase => wbpQPair α χ row N lval ξ z) :=
    Measurable.of_uncurry_left (measurable_wbpQPair_uncurry α hχ row N lval)
  have hpt : ∀ z : Phase, ‖wbpQPair α χ row N lval ξ z‖ ≤ (1 + CQ) * wbpKPair α ξ z := by
    intro z
    change ‖‖rieszKernel α (position ξ - position z) -
        predictionQ α χ row N lval (position ξ - position z)
          (velocity ξ - velocity z)‖‖ ≤
      (1 + CQ) * wbpKPair α ξ z
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    set Y : Pos := position ξ - position z
    set W : Pos := velocity ξ - velocity z
    have hle := norm_sub_le (rieszKernel α Y) (predictionQ α χ row N lval Y W)
    have hQ := hQnorm Y W
    have hKeq : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) :=
      RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) Y
    calc ‖rieszKernel α Y - predictionQ α χ row N lval Y W‖
        ≤ ‖rieszKernel α Y‖ + ‖predictionQ α χ row N lval Y W‖ := hle
      _ ≤ ‖rieszKernel α Y‖ + CQ * ‖Y‖ ^ (-α) := add_le_add le_rfl hQ
      _ = ‖rieszKernel α Y‖ + CQ * ‖rieszKernel α Y‖ := by rw [hKeq]
      _ = (1 + CQ) * ‖rieszKernel α Y‖ := by ring
      _ = (1 + CQ) * wbpKPair α ξ z := rfl
  have hQD : Integrable (fun z : Phase => wbpQPair α χ row N lval ξ z) (vlasovMeasure lawD s) :=
    (hfixD.const_mul (1 + CQ)).mono' hmeasQ.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  have hg_eq : (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      = fun z : Phase => wbpQPair α χ row N lval ξ z := by
    funext z
    simp only [wbpQPair, position, velocity]
    rw [norm_sub_rev]
  have hgD : Integrable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      (vlasovMeasure lawD s) := by
    rw [hg_eq]
    exact hQD
  have hmain := (hbase.integral_lawN_le N hs
    (g := fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
    (fun z => norm_nonneg _) hgD).2
  exact hmain.trans hC

end RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.ProofsB

/-- A nonnegative measurable function bounded by `M` has an integral under the sampling law `lawN N`
at most any bound `X` of its integral under `lawD`. -/
lemma gaC_integral_lawN_le_bdd {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {N : ℕ} {s : ℝ} (hs : s ∈ profileTimeInterval T) {g : Phase → ℝ} (hgm : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) {M : ℝ} (hM : ∀ z, g z ≤ M) {X : ℝ}
    (hX : ∫ z : Phase, g z ∂(vlasovMeasure lawD s) ≤ X) :
    ∫ z : Phase, g z ∂(vlasovMeasure (lawN N) s) ≤ X := by
  haveI : IsFiniteMeasure (vlasovMeasure lawD s) := hbase.isFinite hs
  have hint : Integrable g (vlasovMeasure lawD s) :=
    Integrable.of_bound hgm.aestronglyMeasurable M (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hg0 z)]; exact hM z)
  exact (hbase.integral_lawN_le N hs hg0 hint).2.trans hX

end RieszChaos.ProofsB.TwoLaw
