module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Integrable
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Aux
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Marg

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R0.S10RowsR0Integrable`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma integrable_rieszKernelPair_productLaw_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} {k p : Fin N} (hkp : k ≠ p) :
    Integrable (fun Z : Config N => rieszKernelPair α (Z k, Z p))
      (productLaw (lawN N) s N) := by
  classical
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ (profileTimeInterval_subset hs)
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) :=
    isProbabilityMeasure_productLaw hprob_v
  have hmeas : Measurable (fun Z : Config N => rieszKernelPair α (Z k, Z p)) :=
    measurable_rieszKernelPair_eval α k p
  have hnn : ∀ Z : Config N, 0 ≤ rieszKernelPair α (Z k, Z p) := by
    intro Z; rw [rieszKernelPair_apply]; exact norm_nonneg _
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).2 ?_⟩
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hFmeas : Measurable (fun q : Phase × Phase => rieszKernelPair α q) :=
    measurable_rieszKernelPair α
  calc ∫⁻ Z : Config N, ENNReal.ofReal (rieszKernelPair α (Z k, Z p))
        ∂(productLaw (lawN N) s N)
      = ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (rieszKernelPair α (z, w))
          ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s) := by
        refine lintegral_pair_productLaw_gen (lawN := lawN) (s := s) hkp
          (fun z w => ENNReal.ofReal (rieszKernelPair α (z, w))) ?_
        exact hFmeas.ennreal_ofReal
    _ ≤ ∫⁻ _z : Phase, ENNReal.ofReal Kr ∂(vlasovMeasure (lawN N) s) := by
        refine lintegral_mono fun z => ?_
        have hKint : Integrable (fun w : Phase =>
            ‖rieszKernel α (position w - position z)‖) (vlasovMeasure lawD s) :=
          (hKr s hsprof (position z)).1
        have hKbd : ∫ w : Phase,
            ‖rieszKernel α (position w - position z)‖ ∂(vlasovMeasure lawD s) ≤ Kr :=
          (hKr s hsprof (position z)).2
        have hcongr : (fun w : Phase => ENNReal.ofReal (rieszKernelPair α (z, w))) =
            fun w : Phase => ENNReal.ofReal
              ‖rieszKernel α (position w - position z)‖ := by
          funext w
          rw [rieszKernelPair_apply,
            RieszChaos.Proofs.be_K_norm_comm α (position z) (position w)]
        rw [hcongr]
        exact (hbase.lintegral_lawN_le N hsprof
          (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (position w - position z)‖)).trans
          (lintegral_ofReal_le_of_integral_le hKint (fun w => norm_nonneg _) hKbd)
    _ = ENNReal.ofReal Kr := by
        rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma integrable_predictionQSubKernelPair_productLaw_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {k q : Fin N} (hkq : k ≠ q) :
    Integrable (fun Z : Config N =>
      predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q))
      (productLaw (lawN N) s N) := by
  classical
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ (profileTimeInterval_subset hs)
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) :=
    isProbabilityMeasure_productLaw hprob_v
  have hlpos_b : 0 < signB row N := signB_pos' row hN
  have hlh_b : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  obtain ⟨CD, hCD0, hCD⟩ := predictionQ_sub_rieszKernel_le_uniform hα hχ row hd1
  have hKint := integrable_rieszKernelPair_productLaw_gen (f := f) hbase hframe hα hs hkq
  have hDmeas : Measurable (fun Z : Config N =>
      predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q)) :=
    measurable_predictionQSubKernelPair_eval (α := α) hχ row N (signB row N) k q
  have hDnn : ∀ Z : Config N, 0 ≤ predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q) := by
    intro Z; rw [predictionQSubKernelPair_apply]; exact norm_nonneg _
  have hmono : ∀ Z : Config N,
      ‖predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q)‖ ≤
        CD * rieszKernelPair α (Z k, Z q) := by
    intro Z
    rw [Real.norm_eq_abs, abs_of_nonneg (hDnn Z)]
    rw [predictionQSubKernelPair_apply]
    rw [norm_sub_rev]
    have h := hCD hN hlpos_b hlh_b
      (position (Z k) - position (Z q)) (velocity (Z k) - velocity (Z q))
    simpa [rieszKernelPair_apply] using h
  refine Integrable.mono' (hKint.const_mul CD) hDmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  exact hmono Z

lemma integrable_predictionWNoJ_productLaw_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j p : Fin N) (hpi : p ≠ i) :
    Integrable (fun Z : Config N =>
      predictionWNoJ α χ row N (signB row N) i j p Z)
      (productLaw (lawN N) s N) := by
  classical
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ (profileTimeInterval_subset hs)
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) :=
    isProbabilityMeasure_productLaw hprob_v
  let Dfun : Fin N → Config N → ℝ := fun q Z =>
    ‖rieszKernel α (position (Z p) - position (Z q)) -
      predictionQ α χ row N (signB row N)
        (position (Z p) - position (Z q))
        (velocity (Z p) - velocity (Z q))‖
  let Bfun : Config N → ℝ := fun Z =>
    ‖rieszKernel α (position (Z p) - position (Z i))‖
  have hW_eq : (fun Z : Config N => predictionWNoJ α χ row N (signB row N) i j p Z) =
      fun Z => (1 / (N : ℝ)) *
        ((∑ q ∈ (predictionIndexSet i j).erase p, Dfun q Z) + Bfun Z) := by
    funext Z; rfl
  rw [hW_eq]
  have hsum_int : Integrable (fun Z : Config N =>
      ∑ q ∈ (predictionIndexSet i j).erase p, Dfun q Z) (productLaw (lawN N) s N) := by
    refine integrable_finset_sum' ((predictionIndexSet i j).erase p) ?_
    intro q hq
    have hqp : p ≠ q := by
      have := (Finset.mem_erase.mp hq).1
      exact Ne.symm this
    have hint := integrable_predictionQSubKernelPair_productLaw_gen (f := f) (χ := χ)
      hbase hframe hχ row hrow hα hs hN hqp
    have hEq : Dfun q = fun Z : Config N =>
        predictionQSubKernelPair α χ row N (signB row N) (Z p, Z q) := rfl
    rw [hEq]
    exact hint
  have hB_int : Integrable Bfun (productLaw (lawN N) s N) := by
    have hint := integrable_rieszKernelPair_productLaw_gen (f := f) hbase hframe hα hs hpi
    have hEq : Bfun = fun Z : Config N => rieszKernelPair α (Z p, Z i) := rfl
    rw [hEq]
    exact hint
  exact (hsum_int.add hB_int).const_mul (1 / (N : ℝ))

set_option maxHeartbeats 700000 in

theorem predictionBStar_W_mean_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) {lval : ℝ} (hlval : IsS2Radius row N lval) :
    Integrable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
      (productLaw (lawN N) s N) := by
  classical
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ (profileTimeInterval_subset hs)
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) :=
    isProbabilityMeasure_productLaw hprob_v
  have hfin : IsFiniteMeasure (productLaw (lawN N) s N) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh_l : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  let I := predictionIndexSet i j
  let Cj : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))
  have hCj0 : 0 ≤ Cj := by
    dsimp only [Cj]
    have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
    have hpow : 0 ≤ lval ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hlpos_l.le _
    have hdiv : 0 ≤ signH row N / (N : ℝ) :=
      div_nonneg hh0 (Nat.cast_nonneg N)
    positivity
  have hJbound : ∀ k p Z, ‖predictionJMatrix row N lval flow.Φ s Z k p‖ ≤ Cj := by
    intro k p Z
    rw [Real.norm_eq_abs, abs_of_nonneg
      (predictionJMatrix_nonneg s row hrow hN hlval Z k p)]
    exact predictionJ_le_const_gen hframe hs row hrow hN hlval k p Z
  have hJint : ∀ k p : Fin N, Integrable (fun Z : Config N =>
      predictionJMatrix row N lval flow.Φ s Z k p) (productLaw (lawN N) s N) := by
    intro k p
    have hmeas := measurable_predictionJMatrix_entry flow s row N hN hlpos_l k p
    refine Integrable.of_bound hmeas.aestronglyMeasurable Cj ?_
    filter_upwards with Z
    exact hJbound k p Z
  have hWint : ∀ p ∈ I, Integrable (fun Z : Config N =>
      predictionWNoJ α χ row N (signB row N) i j p Z) (productLaw (lawN N) s N) := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hp).1
    exact integrable_predictionWNoJ_productLaw_gen hbase hframe hχ row hrow hα hs hN i j p hpi
  have hBstar_int : ∀ k ∈ I, Integrable (fun Z : Config N =>
      predictionBStar (predictionJMatrix row N lval flow.Φ s Z) I
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
      (productLaw (lawN N) s N) := by
    intro k hk
    unfold predictionBStar
    refine integrable_finset_sum' I ?_
    intro p hp
    exact ((hWint k hk).add (hWint p hp)).bdd_mul
      (measurable_predictionJMatrix_entry flow s row N hN hlpos_l k p).aestronglyMeasurable
      (Eventually.of_forall fun Z => hJbound k p Z)
  unfold predictionRowMean
  exact (integrable_finset_sum' I hBstar_int).const_mul (1 / (N : ℝ))

end RieszChaos.ProofsB.S10
