module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Assemble
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Pieces1
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Pieces2

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R0.S10RowsR0Assemble`:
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

set_option maxHeartbeats 700000 in
lemma lintegral_rowMean_BStar_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {i j : Fin N} {lval : ℝ} (hlval : IsS2Radius row N lval)
    {CQ Kf Kw CD Kr : ℝ}
    (hCQ0 : 0 ≤ CQ) (hKf0 : 0 ≤ Kf) (hKw0 : 0 ≤ Kw) (hCD0 : 0 ≤ CD) (hKr0 : 0 ≤ Kr)
    (hCD : ∀ (Y W : Pos),
      ‖predictionQ α χ row N (signB row N) Y W - rieszKernel α Y‖ ≤
        CD * ‖rieszKernel α Y‖)
    (hQ : ∀ ξ : Phase, ∫ z : Phase,
        ‖predictionQ α χ row N (signB row N) (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure (lawN N) s) ≤
        CQ * (signB row N) ^ (1 + (row.d : ℝ)))
    (hJf : ∀ z : Phase, ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z'
          ∂(vlasovMeasure (lawN N) s) ≤ Kf)
    (hJw : ∀ z : Phase, ∀ ζ : Pos, ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure (lawN N) s) ≤ Kw)
    (hKr : ∀ ζ : Pos,
        Integrable (fun w : Phase => ‖rieszKernel α (position w - ζ)‖)
          (vlasovMeasure (lawN N) s) ∧
        ∫ w : Phase, ‖rieszKernel α (position w - ζ)‖
          ∂(vlasovMeasure (lawN N) s) ≤ Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal
      (predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
      ∂(productLaw (lawN N) s N) ≤
    ENNReal.ofReal
      (2 * Kf * CQ * (signB row N) ^ (1 + (row.d : ℝ)) +
        (2 * CD * Kw + 2 * Kf * Kr) / (N : ℝ)) := by
  classical
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ (profileTimeInterval_subset hs)
  have hlpos_b : 0 < signB row N := signB_pos' row hN
  have hlh_b : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hbpow0 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg hlpos_b.le _
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcoef0 : 0 ≤ (1 / (N : ℝ)) := by positivity
  let c_rep : ℝ := (1 / (N : ℝ)) * CD * Kw
  let c_dist : ℝ := (1 / (N : ℝ)) * Kf *
    (CQ * (signB row N) ^ (1 + (row.d : ℝ)))
  let c_bare : ℝ := (1 / (N : ℝ)) * Kf * Kr
  have hc_rep0 : 0 ≤ c_rep := by positivity
  have hc_dist0 : 0 ≤ c_dist := by positivity
  have hc_bare0 : 0 ≤ c_bare := by positivity
  let I : Finset (Fin N) := predictionIndexSet i j
  let J : Config N → Fin N → Fin N → ℝ := fun Z k p =>
    if k = p then 0 else
      (1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)
  let D : Config N → Fin N → Fin N → ℝ := fun Z k q =>
    predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q)
  let B : Config N → Fin N → Fin N → ℝ := fun Z k p =>
    rieszKernelPair α (Z k, Z i)
  let W : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signB row N) i j p Z
  let Sdiag : Config N → ℝ := fun Z =>
    ∑ k ∈ I, ∑ q ∈ I.erase k, J Z k q * D Z k q
  let Soff : Config N → ℝ := fun Z =>
    ∑ k ∈ I, ∑ q ∈ I.erase k,
      ∑ p ∈ (I.erase q).erase k, J Z k p * D Z k q
  let SD : Config N → ℝ := fun Z =>
    ∑ k ∈ I, ∑ p ∈ I, ∑ q ∈ I.erase k, J Z k p * D Z k q
  let SB : Config N → ℝ := fun Z =>
    ∑ k ∈ I, ∑ p ∈ I, J Z k p * B Z k k
  let SB' : Config N → ℝ := fun Z =>
    ∑ k ∈ I, ∑ p ∈ I.erase k, J Z k p * B Z k k
  have hJmat : ∀ Z k p,
      predictionJMatrix row N lval flow.Φ s Z k p = J Z k p := by
    intro Z k p
    unfold predictionJMatrix predictionJ
    dsimp only [J]
    by_cases hkp : k = p
    · simp [hkp]
    · simp only [hkp, ite_false, predictionJKernelPair_apply]
  have hJdiag : ∀ Z k, J Z k k = 0 := by
    intro Z k; simp [J]
  have hJsym : ∀ Z k p, J Z k p = J Z p k := by
    intro Z k p
    by_cases hkp : k = p
    · subst hkp; rfl
    · have hpk : p ≠ k := Ne.symm hkp
      dsimp only [J]
      simp only [hkp, hpk, ite_false]
      rw [predictionJKernelPair_symm row N lval flow.Φ s (Z k) (Z p) hN]
  have hW : ∀ Z k, W Z k =
      (1 / (N : ℝ)) * ((∑ q ∈ I.erase k, D Z k q) + B Z k k) := by
    intro Z k
    dsimp only [W, B, D]
    unfold predictionWNoJ
    rfl
  have hJmeas : ∀ k p, Measurable (fun Z : Config N => J Z k p) := by
    intro k p
    dsimp only [J]
    by_cases hkp : k = p
    · simp only [hkp, ite_true]
      exact measurable_const
    · simp only [hkp, ite_false]
      exact (measurable_predictionJKernelPair_eval flow s row N hN hlpos_l k p).const_mul _
  have hDmeas : ∀ k q, Measurable (fun Z : Config N => D Z k q) := by
    intro k q
    exact measurable_predictionQSubKernelPair_eval (α := α) hχ row N (signB row N) k q
  have hBmeas : ∀ k p, Measurable (fun Z : Config N => B Z k p) := by
    intro k p
    exact measurable_rieszKernelPair_eval α k i
  have hJnn : ∀ Z k p, 0 ≤ J Z k p := by
    intro Z k p
    dsimp only [J]
    by_cases hkp : k = p
    · simp only [hkp, ite_true, le_refl]
    · simp only [hkp, ite_false]
      refine mul_nonneg hcoef0 ?_
      rw [predictionJKernelPair_apply]
      exact predictionJKernel_nonneg s row hN hlpos_l (Z k) (Z p)
  have hDnn : ∀ Z k q, 0 ≤ D Z k q := by
    intro Z k q
    dsimp only [D]
    rw [predictionQSubKernelPair_apply]
    exact norm_nonneg _
  have hBnn : ∀ Z k p, 0 ≤ B Z k p := by
    intro Z k p
    dsimp only [B]
    rw [rieszKernelPair_apply]
    exact norm_nonneg _
  have hrow_expand : ∀ Z,
      predictionRowMean I (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          I (fun p => W Z p) k) =
        (2 / ((N : ℝ) ^ 2)) * (SD Z + SB Z) := by
    intro Z
    have hcongr : (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          I (fun p => W Z p) k) =
        fun k => predictionBStar (J Z) I (W Z) k := by
      funext k
      unfold predictionBStar
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hJmat Z k p]
    rw [hcongr]
    exact predictionRowMean_BStar_W_expanded I (J Z) (D Z) (B Z) (W Z)
      (hJsym Z) (hW Z) hNne
  have hSDsplit : ∀ Z, SD Z = Sdiag Z + Soff Z := by
    intro Z
    exact sum_triple_split I (J Z) (D Z) (hJdiag Z)
  have hSBsplit : ∀ Z, SB Z = SB' Z := by
    intro Z
    dsimp only [SB, SB']
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.insert_erase hk]
    rw [Finset.sum_insert (Finset.notMem_erase k I)]
    simp [J]
  
  have hterm_pair : ∀ k q, k ≠ q →
      ∫⁻ Z : Config N, ENNReal.ofReal (J Z k q * D Z k q)
          ∂(productLaw (lawN N) s N) ≤
        ENNReal.ofReal c_rep := by
    intro k q hkq
    have hterm_eq : (fun Z : Config N => J Z k q * D Z k q) =
        fun Z : Config N =>
          ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z q)) *
            predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q) := by
      funext Z
      dsimp only [J, D]
      simp only [hkq, ite_false]
    have hpt : ∀ Z : Config N, J Z k q * D Z k q =
        ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z q)) *
          predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q) :=
      fun Z => congrFun hterm_eq Z
    simp_rw [hpt]
    exact lintegral_pair_J_D_le_gen hbase hframe hχ row hrow hα hs hN hlval hkq
      hCD0 hKw0 hCD hJw
  have hterm_triple : ∀ k p q, k ≠ p → k ≠ q → p ≠ q →
      ∫⁻ Z : Config N, ENNReal.ofReal (J Z k p * D Z k q)
          ∂(productLaw (lawN N) s N) ≤
        ENNReal.ofReal c_dist := by
    intro k p q hkp hkq hpq
    have hterm_eq : (fun Z : Config N => J Z k p * D Z k q) =
        fun Z : Config N =>
          ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) *
            predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q) := by
      funext Z
      dsimp only [J, D]
      simp only [hkp, ite_false]
    have hpt : ∀ Z : Config N, J Z k p * D Z k q =
        ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) *
          predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q) :=
      fun Z => congrFun hterm_eq Z
    simp_rw [hpt]
    exact lintegral_triple_J_D_le_gen (α := α) (T := T) (f := f) (χ := χ)
      hbase hframe hχ row hrow hα hs hN hlval hkp hkq hpq hCD hQ hJf hCQ0 hKf0
  have hterm_bare : ∀ k p, k ≠ p → k ≠ i → p ≠ i →
      ∫⁻ Z : Config N, ENNReal.ofReal (J Z k p * B Z k k)
          ∂(productLaw (lawN N) s N) ≤
        ENNReal.ofReal c_bare := by
    intro k p hkp hki hpi
    have hterm_eq : (fun Z : Config N => J Z k p * B Z k k) =
        fun Z : Config N =>
          ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) *
            rieszKernelPair α (Z k, Z i) := by
      funext Z
      dsimp only [J, B]
      simp only [hkp, ite_false]
    have hpt : ∀ Z : Config N, J Z k p * B Z k k =
        ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) *
          rieszKernelPair α (Z k, Z i) :=
      fun Z => congrFun hterm_eq Z
    simp_rw [hpt]
    exact lintegral_triple_J_K_le_gen (α := α) (T := T) (f := f)
      hbase hframe row hrow hα hs hN hlval hkp hki hpi hKf0 hJf hKr

  
  have hSdiagmeas : Measurable (fun Z : Config N => Sdiag Z) := by
    refine Finset.measurable_sum I fun k hk => ?_
    exact Finset.measurable_sum _ fun q hq => (hJmeas k q).mul (hDmeas k q)
  have hSoffmeas : Measurable (fun Z : Config N => Soff Z) := by
    refine Finset.measurable_sum I fun k hk => ?_
    exact Finset.measurable_sum _ fun q hq =>
      Finset.measurable_sum _ fun p hp => (hJmeas k p).mul (hDmeas k q)
  have hSBmeas : Measurable (fun Z : Config N => SB Z) := by
    refine Finset.measurable_sum I fun k hk => ?_
    exact Finset.measurable_sum _ fun p hp => (hJmeas k p).mul (hBmeas k k)
  have hSB'meas : Measurable (fun Z : Config N => SB' Z) := by
    refine Finset.measurable_sum I fun k hk => ?_
    exact Finset.measurable_sum _ fun p hp => (hJmeas k p).mul (hBmeas k k)
  have hSdiagnn : ∀ Z, 0 ≤ Sdiag Z := by
    intro Z
    exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun q hq =>
      mul_nonneg (hJnn Z k q) (hDnn Z k q)
  have hSoffnn : ∀ Z, 0 ≤ Soff Z := by
    intro Z
    exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun q hq =>
      Finset.sum_nonneg fun p hp => mul_nonneg (hJnn Z k p) (hDnn Z k q)
  have hSBnn : ∀ Z, 0 ≤ SB Z := by
    intro Z
    exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun p hp =>
      mul_nonneg (hJnn Z k p) (hBnn Z k k)
  have hSDnn : ∀ Z, 0 ≤ SD Z := by
    intro Z
    have h := hSDsplit Z
    rw [h]
    exact add_nonneg (hSdiagnn Z) (hSoffnn Z)
  
  have hSdiag_bound :
      ∫⁻ Z : Config N, ENNReal.ofReal (Sdiag Z) ∂(productLaw (lawN N) s N) ≤
        ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_rep)) := by
    have hinner_q : ∀ k ∈ I,
        ∫⁻ Z : Config N, ENNReal.ofReal
            (∑ q ∈ I.erase k, J Z k q * D Z k q)
            ∂(productLaw (lawN N) s N) ≤
          ENNReal.ofReal ((N : ℝ) * c_rep) := by
      intro k hk
      refine lintegral_ofReal_finset_sum_le_const (I.erase k)
        (F := fun q Z => J Z k q * D Z k q) ?_ ?_ hc_rep0
        (card_erase_le_nat I k) ?_
      · intro q hq
        exact (hJmeas k q).mul (hDmeas k q)
      · intro q hq Z
        exact mul_nonneg (hJnn Z k q) (hDnn Z k q)
      · intro q hq
        have hqk : q ≠ k := (Finset.mem_erase.mp hq).1
        exact hterm_pair k q (Ne.symm hqk)
    refine lintegral_ofReal_finset_sum_le_const I
      (F := fun k Z => ∑ q ∈ I.erase k, J Z k q * D Z k q)
      ?_ ?_ (mul_nonneg hNpos.le hc_rep0) (card_le_nat I) hinner_q
    · intro k hk
      exact Finset.measurable_sum _ fun q hq =>
        (hJmeas k q).mul (hDmeas k q)
    · intro k hk Z
      exact Finset.sum_nonneg fun q hq =>
        mul_nonneg (hJnn Z k q) (hDnn Z k q)
  
  have hSoff_bound :
      ∫⁻ Z : Config N, ENNReal.ofReal (Soff Z) ∂(productLaw (lawN N) s N) ≤
        ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * c_dist))) := by
    have hinner_p : ∀ k ∈ I, ∀ q ∈ I.erase k,
        ∫⁻ Z : Config N, ENNReal.ofReal
            (∑ p ∈ (I.erase q).erase k, J Z k p * D Z k q)
            ∂(productLaw (lawN N) s N) ≤
          ENNReal.ofReal ((N : ℝ) * c_dist) := by
      intro k hk q hq
      have hqk : q ≠ k := (Finset.mem_erase.mp hq).1
      have hkq : k ≠ q := Ne.symm hqk
      refine lintegral_ofReal_finset_sum_le_const ((I.erase q).erase k)
        (F := fun p Z => J Z k p * D Z k q) ?_ ?_ hc_dist0
        (card_erase_le_nat (I.erase q) k) ?_
      · intro p hp
        exact (hJmeas k p).mul (hDmeas k q)
      · intro p hp Z
        exact mul_nonneg (hJnn Z k p) (hDnn Z k q)
      · intro p hp
        have hpk : p ≠ k := (Finset.mem_erase.mp hp).1
        have hp_in : p ∈ I.erase q := (Finset.mem_erase.mp hp).2
        have hpq : p ≠ q := (Finset.mem_erase.mp hp_in).1
        exact hterm_triple k p q (Ne.symm hpk) hkq hpq
    have hmid_q : ∀ k ∈ I,
        ∫⁻ Z : Config N, ENNReal.ofReal
            (∑ q ∈ I.erase k, ∑ p ∈ (I.erase q).erase k, J Z k p * D Z k q)
            ∂(productLaw (lawN N) s N) ≤
          ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_dist)) := by
      intro k hk
      refine lintegral_ofReal_finset_sum_le_const (I.erase k)
        (F := fun q Z => ∑ p ∈ (I.erase q).erase k, J Z k p * D Z k q)
        ?_ ?_ (mul_nonneg hNpos.le hc_dist0) (card_erase_le_nat I k) ?_
      · intro q hq
        exact Finset.measurable_sum _ fun p hp =>
          (hJmeas k p).mul (hDmeas k q)
      · intro q hq Z
        exact Finset.sum_nonneg fun p hp =>
          mul_nonneg (hJnn Z k p) (hDnn Z k q)
      · intro q hq
        exact hinner_p k hk q hq
    refine lintegral_ofReal_finset_sum_le_const I
      (F := fun k Z => ∑ q ∈ I.erase k,
        ∑ p ∈ (I.erase q).erase k, J Z k p * D Z k q)
      ?_ ?_ (mul_nonneg hNpos.le (mul_nonneg hNpos.le hc_dist0))
      (card_le_nat I) hmid_q
    · intro k hk
      exact Finset.measurable_sum _ fun q hq =>
        Finset.measurable_sum _ fun p hp => (hJmeas k p).mul (hDmeas k q)
    · intro k hk Z
      exact Finset.sum_nonneg fun q hq =>
        Finset.sum_nonneg fun p hp => mul_nonneg (hJnn Z k p) (hDnn Z k q)
  
  have hSB'_bound :
      ∫⁻ Z : Config N, ENNReal.ofReal (SB' Z) ∂(productLaw (lawN N) s N) ≤
        ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_bare)) := by
    have hinner_p : ∀ k ∈ I,
        ∫⁻ Z : Config N, ENNReal.ofReal
            (∑ p ∈ I.erase k, J Z k p * B Z k k)
            ∂(productLaw (lawN N) s N) ≤
          ENNReal.ofReal ((N : ℝ) * c_bare) := by
      intro k hk
      have hki : k ≠ i := (mem_predictionIndexSet.mp hk).1
      refine lintegral_ofReal_finset_sum_le_const (I.erase k)
        (F := fun p Z => J Z k p * B Z k k) ?_ ?_ hc_bare0
        (card_erase_le_nat I k) ?_
      · intro p hp
        exact (hJmeas k p).mul (hBmeas k k)
      · intro p hp Z
        exact mul_nonneg (hJnn Z k p) (hBnn Z k k)
      · intro p hp
        have hpk : p ≠ k := (Finset.mem_erase.mp hp).1
        have hpI : p ∈ I := (Finset.mem_erase.mp hp).2
        have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
        exact hterm_bare k p (Ne.symm hpk) hki hpi
    refine lintegral_ofReal_finset_sum_le_const I
      (F := fun k Z => ∑ p ∈ I.erase k, J Z k p * B Z k k)
      ?_ ?_ (mul_nonneg hNpos.le hc_bare0) (card_le_nat I) hinner_p
    · intro k hk
      exact Finset.measurable_sum _ fun p hp =>
        (hJmeas k p).mul (hBmeas k k)
    · intro k hk Z
      exact Finset.sum_nonneg fun p hp =>
        mul_nonneg (hJnn Z k p) (hBnn Z k k)
  
  have hSDint_eq :
      ∫⁻ Z : Config N, ENNReal.ofReal (SD Z) ∂(productLaw (lawN N) s N) =
        (∫⁻ Z : Config N, ENNReal.ofReal (Sdiag Z) ∂(productLaw (lawN N) s N)) +
          (∫⁻ Z : Config N, ENNReal.ofReal (Soff Z) ∂(productLaw (lawN N) s N)) := by
    have hcongr : (fun Z : Config N => ENNReal.ofReal (SD Z)) =
        fun Z : Config N =>
          ENNReal.ofReal (Sdiag Z) + ENNReal.ofReal (Soff Z) := by
      funext Z
      rw [hSDsplit Z]
      exact ENNReal.ofReal_add (hSdiagnn Z) (hSoffnn Z)
    rw [hcongr]
    exact lintegral_add_left (hSdiagmeas.ennreal_ofReal) _
  have hSBint_eq :
      ∫⁻ Z : Config N, ENNReal.ofReal (SB Z) ∂(productLaw (lawN N) s N) =
        ∫⁻ Z : Config N, ENNReal.ofReal (SB' Z) ∂(productLaw (lawN N) s N) := by
    apply lintegral_congr
    intro Z
    rw [hSBsplit Z]
  change (∫⁻ Z : Config N, ENNReal.ofReal
      (predictionRowMean I
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          I (fun p => W Z p) k)) ∂(productLaw (lawN N) s N)) ≤ ENNReal.ofReal
      (2 * Kf * CQ * (signB row N) ^ (1 + (row.d : ℝ)) +
        (2 * CD * Kw + 2 * Kf * Kr) / (N : ℝ))
  have hrow_eq : (fun Z : Config N =>
        ENNReal.ofReal (predictionRowMean I
          (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
            I (fun p => W Z p) k))) =
      fun Z : Config N => ENNReal.ofReal (2 / ((N : ℝ) ^ 2)) *
        (ENNReal.ofReal (SD Z) + ENNReal.ofReal (SB Z)) := by
    funext Z
    rw [hrow_expand Z]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / ((N : ℝ) ^ 2)),
      ENNReal.ofReal_add (hSDnn Z) (hSBnn Z)]
  have hSDmeas : Measurable (fun Z : Config N => SD Z) := by
    have h := hSdiagmeas.add hSoffmeas
    have hfun : (fun Z : Config N => SD Z) = fun Z => Sdiag Z + Soff Z := by
      funext Z; exact hSDsplit Z
    rw [hfun]
    exact h
  rw [hrow_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (hSDmeas.ennreal_ofReal)]
  rw [hSDint_eq, hSBint_eq]
  have hb1 : 0 ≤ (N : ℝ) * ((N : ℝ) * c_rep) := mul_nonneg hNpos.le (mul_nonneg hNpos.le hc_rep0)
  have hb2 : 0 ≤ (N : ℝ) * ((N : ℝ) * ((N : ℝ) * c_dist)) :=
    mul_nonneg hNpos.le (mul_nonneg hNpos.le (mul_nonneg hNpos.le hc_dist0))
  have hb3 : 0 ≤ (N : ℝ) * ((N : ℝ) * c_bare) := mul_nonneg hNpos.le (mul_nonneg hNpos.le hc_bare0)
  have hmain_le :
      ENNReal.ofReal (2 / ((N : ℝ) ^ 2)) *
        ((∫⁻ Z : Config N, ENNReal.ofReal (Sdiag Z) ∂(productLaw (lawN N) s N)) +
          (∫⁻ Z : Config N, ENNReal.ofReal (Soff Z) ∂(productLaw (lawN N) s N)) +
          (∫⁻ Z : Config N, ENNReal.ofReal (SB' Z) ∂(productLaw (lawN N) s N))) ≤
      ENNReal.ofReal (2 / ((N : ℝ) ^ 2)) *
        (ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_rep)) +
          ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * c_dist))) +
          ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_bare))) := by
    apply mul_le_mul_right _ _
    exact add_le_add (add_le_add hSdiag_bound hSoff_bound) hSB'_bound
  refine le_trans hmain_le ?_
  have hofsum :
      ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_rep)) +
          ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * c_dist))) +
          ENNReal.ofReal ((N : ℝ) * ((N : ℝ) * c_bare)) =
        ENNReal.ofReal (((N : ℝ) * ((N : ℝ) * c_rep)) +
          ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * c_dist))) +
          ((N : ℝ) * ((N : ℝ) * c_bare))) := by
    rw [← ENNReal.ofReal_add hb1 hb2,
      ← ENNReal.ofReal_add (add_nonneg hb1 hb2) hb3]
  rw [hofsum, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / ((N : ℝ) ^ 2))]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [c_rep, c_dist, c_bare]
  field_simp [hNne]
  apply le_of_eq
  ring

end RieszChaos.ProofsB.S10
