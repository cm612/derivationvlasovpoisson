module

public import RieszChaos.ProofsB.S10.RowControl
public import RieszChaos.ProofsB.S9.RowUniformAdapter

/-!
# Uniform-in-time versions of the new S10 row-control statements

`ProofsB/S10/RowControl.lean` (commit `79af630c8`, one-row S9 adapter work)
states its main theorems for a fixed time `s`, with `hs : s ∈ [0,T]` and
`hS9 : S9JInputRow ... s` before the existential constant and the eventual
threshold in `N`.  The proofs use only time-uniform inputs, so this module
records the same arguments with `∀ s ∈ [0,T]` inside `∀ᶠ N` and with the
uniform S9 record `S9JInputRowUniform`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10.RowS9

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10

theorem predictionRowSum_J_good_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hS9 : S9JInputRowUniform α T f χ row flow)
    (jR : Fin 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (i j : Fin N) (s : ℝ),
        s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
        PredictionGoodRow C α T f χ row flow s N Z →
        predictionRowSum
          (fun k p => predictionJ row N
            (predictionRadii row N jR) flow.Φ s k p Z)
          (predictionIndexSet i j) i
        ≤ K * (C * predictionTarget row N jR) := by
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  refine ⟨K, hK0, ?_⟩
  intro N hN i j s hs Z hgood
  have hset : predictionIndexSet i j = predictionOmitIndex i j j := by
    ext l
    simp only [predictionIndexSet, predictionOmitIndex, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hJle : ∀ k ∈ predictionIndexSet i j,
      predictionJ row N (predictionRadii row N jR) flow.Φ s i k Z ≤
        K * predictionH row N (predictionRadii row N jR) flow.Φ s i k Z := by
    intro k hk
    exact hK N hN s hs (predictionRadii row N jR)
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

theorem eq_trpred_good_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform α T f χ row flow)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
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
  intro s hs i j Z hgood hS5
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
      exact hK N hN s hs (signB row N) (by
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

theorem predictionBStar_W_mean_le_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hS9 : S9JInputRowUniform α T f χ row flow)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N) (lval : ℝ), IsS2Radius row N lval →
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
  filter_upwards [hCf_ev, hCw_ev, hCQ_ev] with N hCfN hCwN hCQN
  intro s hs hN i j lval hlval
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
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
    exact hCfN s hs lval hlval z
  have hJw : ∀ z : Phase, ∀ ζ : Pos, ∫ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kw := by
    intro z ζ
    dsimp only [Kw]
    exact hCwN s hs lval hlval z ζ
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

theorem s10RowInputsR0_eventually_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hS9 : S9JInputRowUniform α T f χ row flow)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N),
      S10RowInputsR0 α T f χ row flow s N i j C η := by
  obtain ⟨C, hC0, hCev⟩ :=
    predictionBStar_W_mean_le_row_uniform hbase hframe hχ hrow hα hd2 hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hNev
  intro s hs hN i j
  have hB1 := hNev s hs hN i j (signBPrime row N) (Or.inr rfl)
  have hB0 := hNev s hs hN i j (signB row N) (Or.inl rfl)
  exact
    { B1W_mean := hB1.2
      B0W_mean := hB0.2
      int_B1W := predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inr rfl)
      int_B0W := predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inl rfl) }


/-- Official-hypothesis form of `predictionRowSum_J_good_row_uniform`
(one-row S9 without any subcritical cap). -/
theorem predictionRowSum_J_good_row_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (jR : Fin 2) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (i j : Fin N) (s : ℝ),
        s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
        PredictionGoodRow C α T f χ row flow s N Z →
        predictionRowSum
          (fun k p => predictionJ row N
            (predictionRadii row N jR) flow.Φ s k p Z)
          (predictionIndexSet i j) i
        ≤ K * (C * predictionTarget row N jR) :=
  predictionRowSum_J_good_row_uniform hC
    (s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2) jR

/-- Official-hypothesis form of `eq_trpred_good_row_uniform`. -/
theorem eq_trpred_good_row_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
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
                ‖predictionDelta α f s N Z i‖ :=
  eq_trpred_good_row_uniform hC hrow
    (s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2) hn hexp

/-- Official-hypothesis form of `predictionBStar_W_mean_le_row_uniform`. -/
theorem predictionBStar_W_mean_le_row_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N) (lval : ℝ), IsS2Radius row N lval →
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
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
  predictionBStar_W_mean_le_row_uniform hbase hframe hχ hrow hα hd2
    (s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2) η hη

/-- Official-hypothesis form of `s10RowInputsR0_eventually_row_uniform`. -/
theorem s10RowInputsR0_eventually_row_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N),
      S10RowInputsR0 α T f χ row flow s N i j C η :=
  s10RowInputsR0_eventually_row_uniform hbase hframe hχ hrow hα hd2
    (s9JInputRowUniform_proved hbase hframe hχ hrow hα hd2) η hη

end RieszChaos.ProofsB.S10.RowS9
