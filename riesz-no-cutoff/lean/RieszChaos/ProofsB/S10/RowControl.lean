module

public import RieszChaos.ProofsB.S9.RowAdapter
public import RieszChaos.ProofsB.S10.S10Trpred
public import RieszChaos.ProofsB.S4.S4Row
public import RieszChaos.ProofsB.S3.GoodRowMain
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Fields

@[expose] public section
/-!
# One-row S10 row controls (`PredictionGoodRow`, `eq_trpred_good_row`, r=0 rows)

Fixed-row S10 interfaces for B2: the one-row good event
`PredictionGoodRow` (from `S3/GoodRowDefs.lean`), its `H`-row bound, the
`J`-row sum and `eq:trpred` controls on that event, and the exact `r = 0`
fields `B1W_mean`, `B0W_mean` of `S10RowInputsR0`.  All consume
`S9JInputRow` for the fixed row and hence only require
`(row.d : ℝ) ≤ 2 - α`, with no `α ≤ maxSubcriticalAlpha`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10.RowS9

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10

/-- Row control from the one-row good event: the row sum of `H^l` at radius
`j` is bounded by the target of `eq:good`. -/
theorem prediction_row_good_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (Z : Config N)
    (hgood : PredictionGoodRow C α T f χ row flow s N Z)
    (j : Fin 2) (i j₁ j₂ : Fin N) :
    predictionHSum row N (predictionRadii row N j) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget row N j := by
  have hgoodAt := hgood j i j₁ j₂
  unfold PredictionRowGoodAt at hgoodAt
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH row N) := by
    refine ⟨le_rfl, ?_⟩
    unfold signH lengthScale
    positivity
  have h0 := hgoodAt 0 h0mem
  have hproc : predictionForceProcess α T χ f row flow s N
      (predictionRadii row N j) i j₁ j₂ 0 Z = 0 := by
    simp [predictionForceProcess]
  rw [hproc] at h0
  simpa using h0

/-- The row sum of `J^l` on `I` from the one-row good event and
`S9JInputRow`. -/
theorem predictionRowSum_J_good_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    (hgood : PredictionGoodRow C α T f χ row flow s N Z)
    (hS9 : S9JInputRow α T f χ row flow s)
    (jR : Fin 2) (hN : 1 ≤ N) (i j : Fin N) :
    ∃ K : ℝ, 0 ≤ K ∧
      predictionRowSum
        (fun k p => predictionJ row N
          (predictionRadii row N jR) flow.Φ s k p Z)
        (predictionIndexSet i j) i
      ≤ K * (C * predictionTarget row N jR) := by
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  refine ⟨K, hK0, ?_⟩
  have hset : predictionIndexSet i j = predictionOmitIndex i j j := by
    ext l
    simp only [predictionIndexSet, predictionOmitIndex, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hJle : ∀ k ∈ predictionIndexSet i j,
      predictionJ row N (predictionRadii row N jR) flow.Φ s i k Z ≤
        K * predictionH row N (predictionRadii row N jR) flow.Φ s i k Z := by
    intro k hk
    exact hK N hN (predictionRadii row N jR)
      ((isS2Radius_iff_exists_fin2 row N _).mpr ⟨jR, rfl⟩) i k Z
  have hsum := Finset.sum_le_sum hJle
  have hfactor : K * (∑ k ∈ predictionIndexSet i j,
        predictionH row N (predictionRadii row N jR) flow.Φ s i k Z) ≤
      K * (C * predictionTarget row N jR) := by
    have hH := prediction_row_good_bound hC flow s N Z hgood jR i j j
    have heq : predictionHSum row N (predictionRadii row N jR) flow.Φ s i j j Z =
        ∑ k ∈ predictionIndexSet i j,
          predictionH row N (predictionRadii row N jR) flow.Φ s i k Z := by
      unfold predictionHSum
      rw [hset]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hH hK0
  refine le_trans ?_ hfactor
  unfold predictionRowSum
  calc ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (predictionRadii row N jR) flow.Φ s i k Z
      ≤ ∑ k ∈ predictionIndexSet i j,
          K * predictionH row N (predictionRadii row N jR) flow.Φ s i k Z := hsum
    _ = K * (∑ k ∈ predictionIndexSet i j,
          predictionH row N (predictionRadii row N jR) flow.Φ s i k Z) := by
          rw [Finset.mul_sum]

/-- Assembled `eq:trpred` on the one-row good event, from `S9JInputRow` and
`S5VariationInput`. -/
theorem eq_trpred_good_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRow α T f χ row flow s)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow C α T f χ row flow s N Z →
        S5VariationInput α T f χ row flow n s N i j Z C0 C0' →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          variationSize
              (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ row N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ row N (signB row N) flow.Φ s i k Z *
                  predictionVerr α f χ row N flow.Φ s n i j Z C0 k)
            + ((N : ℝ) ^ (-100 : ℝ)) *
                ‖predictionDelta α f s N Z i‖ := by
  intro C0 C0' hC0'
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  have hKC : 0 ≤ K * C := mul_nonneg hK0 hC
  filter_upwards [eventually_rowJ_le_half_and_tail (row := row) hrow hKC hC0' hn hexp,
    eventually_ge_atTop (1 : ℕ)] with N hrowtail hN
  intro i j Z hgood hS5
  have hrow0' : predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ K * (C * predictionTarget row N 0) := by
    have hset : predictionRadii row N 0 = signB row N :=
      predictionRadii_zero row N
    have hsum : ∑ k ∈ predictionIndexSet i j,
          predictionJ row N (signB row N) flow.Φ s i k Z ≤
        ∑ k ∈ predictionIndexSet i j,
          K * predictionH row N (signB row N) flow.Φ s i k Z := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact hK N hN (signB row N) (by
        rw [← hset]
        exact (isS2Radius_iff_exists_fin2 row N _).mpr ⟨0, rfl⟩) i k Z
    unfold predictionRowSum
    calc ∑ k ∈ predictionIndexSet i j,
          predictionJ row N (signB row N) flow.Φ s i k Z
        ≤ ∑ k ∈ predictionIndexSet i j,
            K * predictionH row N (signB row N) flow.Φ s i k Z := hsum
      _ = K * (∑ k ∈ predictionIndexSet i j,
            predictionH row N (signB row N) flow.Φ s i k Z) := by
            rw [Finset.mul_sum]
      _ ≤ K * (C * predictionTarget row N 0) := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            have hsetidx : predictionIndexSet i j = predictionOmitIndex i j j := by
              ext l
              simp only [predictionIndexSet, predictionOmitIndex, Finset.mem_erase,
                Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            have hH := prediction_row_good_bound hC flow s N Z hgood 0 i j j
            have heq : predictionHSum row N (predictionRadii row N 0)
                flow.Φ s i j j Z =
                ∑ k ∈ predictionIndexSet i j,
                  predictionH row N (predictionRadii row N 0)
                    flow.Φ s i k Z := by
              unfold predictionHSum; rw [hsetidx]
            rw [heq, hset] at hH
            exact hH
  have hrowJ_nn : 0 ≤ predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i := by
    unfold predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hcond := hrowtail _ hrowJ_nn hrow0'
  exact trpred_of_S5 hrow hN hn hS5 hcond.1 hcond.2


set_option maxHeartbeats 700000 in
/-- Exact asymptotic mean-row bound for `B_l^* W^{b,-j}` (`r = 0`),
uniform over the two admissible radii `lval = b, b'`; both the `lintegral`
bound (needed for integrability) and the Bochner integral bound are recorded. -/
theorem predictionBStar_W_mean_le_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N)
      (lval : ℝ), IsS2Radius row N lval →
      (∫⁻ Z : Config N, ENNReal.ofReal
        (predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
        ∂(productLaw f s N) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹))) ∧
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  obtain ⟨Cf, hCf0, hCf_ev⟩ := hS9.eqJ_first η hη
  obtain ⟨Cw, hCw0, hCw_ev⟩ := hS9.eqJ_weighted η hη
  obtain ⟨CQ, hCQ0, hCQ_ev⟩ :=
    s2_conditional_Q_close_proved (f := f) hbase hχ hrow hα hd2
  have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  obtain ⟨CD, hCD0, hCD_unif⟩ :=
    predictionQ_sub_rieszKernel_le_uniform hα hχ row hd1
  obtain ⟨Kr, hKr0, hKr_all⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  let Ctot : ℝ := 2 * Cf * CQ + 2 * CD * Cw + 2 * Cf * Kr
  have hCtot0 : 0 ≤ Ctot := by
    dsimp only [Ctot]
    positivity
  refine ⟨Ctot, hCtot0, ?_⟩
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  filter_upwards [hCf_ev, hCw_ev, hCQ_ev] with N hCfN hCwN hCQN
  intro hN i j lval hlval
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  have hh2_0 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
  have hHle1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hHpos : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hh2le : (signH row N) ^ 2 ≤ 1 := by nlinarith [hHpos, hHle1]
  have hlpos_b : 0 < signB row N := signB_pos' row hN
  have hlh_b : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hbpow0 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg hlpos_b.le _
  let Kf : ℝ := Cf * (N : ℝ) ^ η * (signH row N) ^ 2
  let Kw : ℝ := Cw * (N : ℝ) ^ η
  have hKf0 : 0 ≤ Kf := by
    dsimp only [Kf]
    positivity
  have hKw0 : 0 ≤ Kw := by
    dsimp only [Kw]
    positivity
  have hJf : ∀ z : Phase, ∫ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s) ≤ Kf := by
    intro z
    dsimp only [Kf]
    exact hCfN lval hlval z
  have hJw : ∀ z : Phase, ∀ ζ : Pos, ∫ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kw := by
    intro z ζ
    dsimp only [Kw]
    exact hCwN lval hlval z ζ
  have hQ : ∀ ξ : Phase, ∫ z : Phase,
      ‖predictionQ α χ row N (signB row N) (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f s) ≤
      CQ * (signB row N) ^ (1 + (row.d : ℝ)) := by
    intro ξ
    exact hCQN (signB row N) (Or.inl rfl) s hsprof ξ
  have hCD : ∀ (Y W : Pos),
      ‖predictionQ α χ row N (signB row N) Y W - rieszKernel α Y‖ ≤
        CD * ‖rieszKernel α Y‖ :=
    fun Y W => hCD_unif hN hlpos_b hlh_b Y W
  have hKr : ∀ ζ : Pos,
      Integrable (fun w : Phase => ‖rieszKernel α (position w - ζ)‖)
        (vlasovMeasure f s) ∧
      ∫ w : Phase, ‖rieszKernel α (position w - ζ)‖
        ∂(vlasovMeasure f s) ≤ Kr :=
    fun ζ => hKr_all s hsprof ζ
  have hlint := lintegral_rowMean_BStar_le (α := α) (T := T) (f := f) (χ := χ)
    (i := i) (j := j) hbase hframe hχ hrow hα hs hN hlval
    hCQ0 hKf0 hKw0 hCD0 hKr0 hCD hQ hJf hJw hKr
  have hgoal0 : 0 ≤ Ctot * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hbplus : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹ := add_nonneg (mul_nonneg hh2_0 hbpow0) hNinv0
    exact mul_nonneg (mul_nonneg hCtot0 hNη0) hbplus
  have hlint' :
      ∫⁻ Z : Config N, ENNReal.ofReal
        (predictionRowMean (predictionIndexSet i j)
          (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
            (predictionIndexSet i j)
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k))
        ∂(productLaw f s N) ≤
      ENNReal.ofReal
        (Ctot * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹)) := by
    refine le_trans hlint ?_
    apply ENNReal.ofReal_le_ofReal
    have hconst := row_const_ineq (Cf := Cf) (Cw := Cw) (CQ := CQ) (CD := CD)
      (Kr := Kr) (h2 := (signH row N) ^ 2)
      (b := (signB row N) ^ (1 + (row.d : ℝ)))
      (N := (N : ℝ)) (Nη := (N : ℝ) ^ η)
      hCf0 hCw0 hCQ0 hCD0 hKr0 hh2_0 hh2le hbpow0 hNpos hNη0
    simpa [Kf, Kw, Ctot] using hconst
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hmeas : Measurable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)) :=
    measurable_predictionRowMean_BStar hχ flow s row N hN hlpos_l i j
  have hnn : ∀ Z : Config N, 0 ≤
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k) :=
    fun Z => predictionRowMean_BStar_nonneg row hrow s hN hlval i j Z
  refine ⟨hlint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (μ := productLaw f s N)
    (Eventually.of_forall hnn) hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hgoal0 hlint'

set_option maxHeartbeats 700000 in
/-- Exact `r = 0` `S10RowInputs` fields hold eventually in `N` with a single
constant `C ≥ 0`, uniformly over `i, j`, from the explicit `S9JInput`. -/
theorem s10RowInputsR0_eventually_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      S10RowInputsR0 α T f χ row flow s N i j C η := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le_row hbase hframe hχ hrow hα hd2 hs hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hNev
  intro hN i j
  have hB1 := hNev hN i j (signBPrime row N) (Or.inr rfl)
  have hB0 := hNev hN i j (signB row N) (Or.inl rfl)
  exact
    { B1W_mean := hB1.2
      B0W_mean := hB0.2
      int_B1W := predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inr rfl)
      int_B0W := predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inl rfl) }

end RieszChaos.ProofsB.S10.RowS9
