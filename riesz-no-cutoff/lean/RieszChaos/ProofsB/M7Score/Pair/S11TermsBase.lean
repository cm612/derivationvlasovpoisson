module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.S10.Corrected.Defs

public import RieszChaos.ProofsB.Cut.CutMicroRows

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.S11Aux

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Nonnegativity and regularity of the soft pieces -/

lemma m7sc_predictionWNoJ_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (hN : 1 ≤ N) (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    0 ≤ predictionWNoJ α χ row N lval i j k Z := by
  unfold predictionWNoJ
  have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  refine mul_nonneg hNpos ?_
  refine add_nonneg ?_ (norm_nonneg _)
  refine Finset.sum_nonneg fun p _ => norm_nonneg _

lemma m7sc_predictionVerrSoft_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    ∀ k ∈ predictionIndexSet i j,
      0 ≤ predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun p q => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s p q Z
  let J1 : Fin N → Fin N → ℝ :=
    fun p q => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s p q Z
  have hJ0nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J0 p q := fun p q hp hq =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s p q Z
  have hJ1nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J1 p q := fun p q hp hq =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s p q Z
  let Wb : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbp : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let Δ : Fin N → ℝ := fun p => ‖predictionDeltaNoJ α f s N j Z p‖
  have hWb0 : ∀ p ∈ I, 0 ≤ Wb p := fun p hp =>
    m7sc_predictionWNoJ_nonneg α χ row N hN _ i j p Z
  have hWbp0 : ∀ p ∈ I, 0 ≤ Wbp p := fun p hp =>
    m7sc_predictionWNoJ_nonneg α χ row N hN _ i j p Z
  have hΔ0 : ∀ p ∈ I, 0 ≤ Δ p := fun p hp => norm_nonneg _
  have hsum0 : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p := by
    intro p hp
    exact Finset.sum_nonneg fun r _ =>
      predictionBStarPow_nonneg hJ0nn hWb0 r p hp
  have hB20 : 0 ≤ predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k :=
    predictionBStar_nonneg hJ1nn hsum0 k hk
  have hB30 : 0 ≤ predictionBStar J1 I
      (predictionBStarPow J0 I (n - 1) Δ) k :=
    predictionBStar_nonneg hJ1nn (predictionBStarPow_nonneg hJ0nn hΔ0 (n - 1)) k hk
  show 0 ≤ Wbp k + predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k +
    C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k
  exact add_nonneg (add_nonneg (hWbp0 k hk) hB20) (mul_nonneg hC0 hB30)

lemma m7sc_sourceRow_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (Z : Config N) :
    0 ≤ sourceRow α χ row N i j Z := by
  unfold sourceRow wbpQPair
  have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  exact mul_nonneg hNpos (Finset.sum_nonneg fun k _ => norm_nonneg _)

lemma m7sc_sourceRow_measurable (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (i j : Fin N) :
    Measurable (fun Z : Config N => sourceRow α χ row N i j Z) := by
  unfold sourceRow
  refine measurable_const.mul (Finset.measurable_sum (predictionIndexSet i j) (fun k _ => ?_))
  let F : Phase × Phase → ℝ := Function.uncurry (wbpQPair α χ row N (signB row N))
  have hF : Measurable F := measurable_wbpQPair_uncurry α hχ row N (signB row N)
  have hpair : Measurable (fun Z : Config N => (Z i, Z k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have hFk : Measurable (fun Z : Config N => F (Z i, Z k)) := hF.comp hpair
  convert hFk using 1
  rfl

lemma m7sc_softJ_eq_sub (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) :
    softJ α f χ row N Φ s n i j Z C0 =
      trpredSoft α f χ row N Φ s n i j Z C0 - sourceRow α χ row N i j Z := by
  rw [trpredSoft_eq_sourceRow_add_softJ]
  ring

lemma m7sc_softJ_indep (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (C0 : ℝ) (hSrc : ∀ (W : Config N) (z : Phase),
      sourceRow α χ row N i j (Function.update W j z) = sourceRow α χ row N i j W)
    (hTr : ∀ (W : Config N) (z : Phase),
      trpredSoft α f χ row N Φ s n i j (Function.update W j z) C0 =
        trpredSoft α f χ row N Φ s n i j W C0)
    (W : Config N) (z : Phase) :
    softJ α f χ row N Φ s n i j (Function.update W j z) C0 =
      softJ α f χ row N Φ s n i j W C0 := by
  rw [m7sc_softJ_eq_sub, m7sc_softJ_eq_sub, hSrc W z, hTr W z]

/-! ## The cutoff factor `1 - η C^{ij}` -/

lemma m7sc_oneMinus_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (i j : Fin N) (Z : Config N) :
    0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z ∧
      1 - transEta χ row N u * switchCij χ row N i j Z ≤ 1 := by
  have hη := transEta_mem_Icc (χ := χ) hχ row hN hu0
  have hC := switchCij_mem_Icc hχ row hN i j Z
  constructor <;> nlinarith

/-! ## Bound for the `sourceRow` contribution at fixed `u` -/

lemma m7sc_sourceRow_term_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {η0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hij : i ≠ j) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    (hSrcMeas : Measurable (fun Z : Config N => sourceRow α χ row N i j Z))
    (hSrcIndep : ∀ (W : Config N) (z : Phase),
      sourceRow α χ row N i j (Function.update W j z) = sourceRow α χ row N i j W)
    (hSrc0 : ∀ Z, 0 ≤ sourceRow α χ row N i j Z)
    (hSrcInt : Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
      (productLaw f s N))
    (Cm Cs : ℝ) (hCm0 : 0 ≤ Cm) (hCs0 : 0 ≤ Cs) (hη0 : 0 ≤ η0)
    (hM1 : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          sourceRow α χ row N i j Z) (productLaw f s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z
          ∂(productLaw f s N)) ≤
        Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N))
    (hSrcBd : (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N)) ≤
      Cs * (N : ℝ) ^ η0 * signB row N ^ (1 + (row.d : ℝ))) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z))
      ∂(productLaw f s N)) ≤
    Cm * Cs * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) *
      (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hu40 : 40 * signm row N ≤ u
  · have hzero : ∀ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z)) = 0 := by
      intro Z
      have hcut := rowSource_cutoff_eq_zero (α := α) hχ hrow hN i j Z hu40
      have : (1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) = 0 := by
        calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sourceRow α χ row N i j Z)
            = ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                sourceRow α χ row N i j Z) *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) := by ring
          _ = 0 := by rw [hcut, zero_mul]
      rw [this, mul_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero]
    have hRhs0 : 0 ≤ Cm * Cs * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) *
        (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
      have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row hN).le _
      have hBd : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (signB_pos' row hN).le _
      have hNpow : 0 ≤ (N : ℝ) ^ (2 * η0) := Real.rpow_nonneg (by positivity) _
      have hsum : 0 ≤ u + signRstar row N := by linarith [hu.1, (signRstar_pos row hN).le]
      have hind : 0 ≤ (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      positivity
    exact hRhs0
  · push Not at hu40
    have hle40 : u ≤ 40 * signm row N := le_of_lt hu40
    have hind : (if u ≤ 40 * signm row N then (1 : ℝ) else 0) = 1 := ite_eq_left hle40
    rw [hind, mul_one]
    -- drop the cutoff using `0 ≤ 1 - η C ≤ 1`
    have hdom : ∀ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z)) ≤
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) := by
      intro Z
      have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow) (s := s) (N := N) Z
      have ho := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
      have hD := hDnn Z
      have hS := hSrc0 Z
      have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          sourceRow α χ row N i j Z := mul_nonneg hD hS
      have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) ≤
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z :=
        mul_le_of_le_one_left hprod ho.2
      exact mul_le_mul_of_nonneg_left hmul hg.1
    have hmaj0 : ∀ Z : Config N,
        0 ≤ goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) := by
      intro Z
      exact mul_nonneg (goodIndRow_mem_Icc Z).1 (mul_nonneg (hDnn Z) (hSrc0 Z))
    have hstep : (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z))
        ∂(productLaw f s N)) ≤
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z) ∂(productLaw f s N) := by
      refine integral_le_of_pointwise_le hdom hmaj0 ?_
      have := hM1.1
      refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
      ring
    have hM1' : (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z ∂(productLaw f s N)) ≤
        Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N) := hM1.2
    have hstep2 : (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z) ∂(productLaw f s N)) =
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z ∂(productLaw f s N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun Z => ?_))
      ring
    have hstep3 := le_trans (le_trans hstep (le_of_eq hstep2)) hM1'
    have hRpos : 0 ≤ (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N)) :=
      integral_nonneg (fun Z => hSrc0 Z)
    have hCmN : 0 ≤ Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
        signRstar row N ^ (row.d : ℝ) := by
      have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row hN).le _
      have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
      have hsum : 0 ≤ u + signRstar row N := by linarith [hu.1, (signRstar_pos row hN).le]
      positivity
    have hstep4 := le_trans hstep3 (mul_le_mul_of_nonneg_left hSrcBd hCmN)
    have hpow_eq : (N : ℝ) ^ η0 * (N : ℝ) ^ η0 = (N : ℝ) ^ (2 * η0) := by
      rw [← Real.rpow_add hNpos]
      congr 1; ring
    calc (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sourceRow α χ row N i j Z)) ∂(productLaw f s N))
        ≤ (Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
            signRstar row N ^ (row.d : ℝ)) *
            (Cs * (N : ℝ) ^ η0 * signB row N ^ (1 + (row.d : ℝ))) := hstep4
      _ = Cm * Cs * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
            (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) := by
          rw [← hpow_eq]; ring


/-! ## Bound for the `softJ` contribution at fixed `u` -/

lemma m7sc_softJ_term_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {η0 : ℝ} {C0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    (hSJ0 : ∀ Z : Config N, 0 ≤ softJ α f χ row N flow.Φ s n i j Z C0)
    (hSJint : Integrable (fun Z : Config N => softJ α f χ row N flow.Φ s n i j Z C0)
      (productLaw f s N))
    (Cm Cb : ℝ) (hCm0 : 0 ≤ Cm) (hCb0 : 0 ≤ Cb) (hη0 : 0 ≤ η0)
    (hM1 : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) (productLaw f s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0
          ∂(productLaw f s N)) ≤
        Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, softJ α f χ row N flow.Φ s n i j Z C0 ∂(productLaw f s N))
    (hSJBd : (∫ Z : Config N, softJ α f χ row N flow.Φ s n i j Z C0
        ∂(productLaw f s N)) ≤
      Cb * (N : ℝ) ^ η0 *
        ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
          (N : ℝ)⁻¹)) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw f s N)) ≤
    Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (u + signRstar row N) *
      ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
        (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdom : ∀ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0)) ≤
      goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) := by
    intro Z
    have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (s := s) (N := N) Z
    have ho := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
    have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        softJ α f χ row N flow.Φ s n i j Z C0 :=
      mul_nonneg (hDnn Z) (hSJ0 Z)
    have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) ≤
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0 :=
      mul_le_of_le_one_left hprod ho.2
    exact mul_le_mul_of_nonneg_left hmul hg.1
  have hmaj0 : ∀ Z : Config N,
      0 ≤ goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) := by
    intro Z
    exact mul_nonneg (goodIndRow_mem_Icc Z).1 (mul_nonneg (hDnn Z) (hSJ0 Z))
  have hstep : (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw f s N)) ≤
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0) ∂(productLaw f s N) := by
    refine integral_le_of_pointwise_le hdom hmaj0 ?_
    refine hM1.1.congr (Filter.Eventually.of_forall (fun Z => ?_))
    ring
  have hstep2 : (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0) ∂(productLaw f s N)) =
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0 ∂(productLaw f s N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun Z => ?_))
    ring
  have hstep3 := le_trans (le_trans hstep (le_of_eq hstep2)) hM1.2
  have hSJpos : 0 ≤ ∫ Z : Config N, softJ α f χ row N flow.Φ s n i j Z C0
      ∂(productLaw f s N) := integral_nonneg (fun Z => hSJ0 Z)
  have hCmN : 0 ≤ Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
      signRstar row N ^ (row.d : ℝ) := by
    have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN).le _
    have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
    have hsum : 0 ≤ u + signRstar row N := by linarith [hu.1, (signRstar_pos row hN).le]
    positivity
  have hstep4 := le_trans hstep3 (mul_le_mul_of_nonneg_left hSJBd hCmN)
  have hpow_eq : (N : ℝ) ^ η0 * (N : ℝ) ^ η0 = (N : ℝ) ^ (2 * η0) := by
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  calc (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              softJ α f χ row N flow.Φ s n i j Z C0)) ∂(productLaw f s N))
      ≤ (Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ)) *
          (Cb * (N : ℝ) ^ η0 *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹)) := hstep4
    _ = Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (u + signRstar row N) *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹) := by
        rw [← hpow_eq]; ring
