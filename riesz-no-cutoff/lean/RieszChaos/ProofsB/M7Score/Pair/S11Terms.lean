module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.S10.Corrected.Defs

public import RieszChaos.ProofsB.Cut.CutMicroRows

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.M7Score.Pair.S11TermsBase

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## The bare-force coefficient weight -/

lemma m7sc_bareWeight_mem_Icc {N : ℕ} (ci : Config N → Fin N → ℝ) (bound : ℝ)
    (j p : Fin N) (Z : Config N) (hci : ∀ q, 0 ≤ ci Z q) (hbound : 0 ≤ bound) :
    0 ≤ bareWeight ci bound j p Z ∧ bareWeight ci bound j p Z ≤ bound := by
  classical
  unfold bareWeight
  by_cases hp : p = j
  · simp [hp, hbound]
  · simp only [hp, ite_false]
    by_cases hsum : (∑ q : Fin N, ci Z q) ≤ bound
    · simp only [hsum, ite_true]
      exact ⟨hci p, le_trans (Finset.single_le_sum (fun q _ => hci q) (Finset.mem_univ p)) hsum⟩
    · simp only [hsum, ite_false]
      exact ⟨le_rfl, hbound⟩

/-! ## Bound for the bare-force contribution at fixed `u` -/

lemma m7sc_bare_term_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {η0 : ℝ} {C0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hij : i ≠ j) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hprob : IsProbabilityMeasure (productLaw f s N))
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    (ci : Config N → Fin N → ℝ)
    (Cb : ℝ) (hCb0 : 0 ≤ Cb) (hη0 : 0 ≤ η0)
    (hci : ∀ Z p, 0 ≤ ci Z p)
    (hcibd : ∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
      ∑ p : Fin N, ci Z p ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ))
    (hciind : ∀ (W : Config N) (z : Phase) (p : Fin N),
      ci (Function.update W j z) p = ci W p)
    (hcimeas : ∀ p : Fin N, Measurable (fun Z : Config N => ci Z p))
    (hcidecomp : ∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
      trpredBare α f χ row N flow.Φ s n i j Z C0 =
        ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j))
    (Cm : ℝ) (hCm0 : 0 ≤ Cm)
    (hM1w : ∀ p : Fin N, p ≠ j →
      Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ‖rieszKernel α (position (Z j) - position (Z p))‖ *
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
        (productLaw f s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - position (Z p))‖ *
            bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
          ∂(productLaw f s N)) ≤
        Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N,
            bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
            ∂(productLaw f s N)) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredBare α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw f s N)) ≤
    Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
  classical
  haveI := hprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbound0 : 0 ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ) := by
    have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
    positivity
  have hw00 : ∀ p : Fin N, ∀ Z,
      0 ≤ bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z :=
    fun p Z => (m7sc_bareWeight_mem_Icc ci _ j p Z (hci Z) hbound0).1
  have hwb : ∀ p : Fin N, ∀ Z,
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z ≤
        Cb * (N : ℝ) ^ η0 / (N : ℝ) :=
    fun p Z => (m7sc_bareWeight_mem_Icc ci _ j p Z (hci Z) hbound0).2
  have hwmeas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) := by
    intro p
    have hsum_meas : Measurable (fun Z : Config N => ∑ q : Fin N, ci Z q) :=
      Finset.measurable_sum _ (fun q _ => hcimeas q)
    by_cases hp : p = j
    · have hzero : (fun Z : Config N =>
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) = fun _ => 0 := by
        funext Z
        unfold bareWeight
        simp [hp]
      rw [hzero]
      exact measurable_const
    · have heq : (fun Z : Config N =>
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) =
          fun Z => if (∑ q : Fin N, ci Z q) ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ)
            then ci Z p else 0 := by
        funext Z
        unfold bareWeight
        simp [hp]
      rw [heq]
      exact Measurable.ite (measurableSet_le hsum_meas measurable_const)
        (hcimeas p) measurable_const
  have hwint : ∀ p : Fin N, Integrable (fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) (productLaw f s N) := by
    intro p
    refine Integrable.of_bound (μ := productLaw f s N) (f := fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
      (hwmeas p).aestronglyMeasurable (Cb * (N : ℝ) ^ η0 / (N : ℝ)) ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (hw00 p Z)]
    exact hwb p Z
  -- terms of the majorant
  let term : Fin N → Config N → ℝ := fun p Z =>
    goodIndRow α T f χ row flow s N Z *
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
      ‖rieszKernel α (position (Z j) - position (Z p))‖ *
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
  have hterm_int : ∀ p : Fin N, Integrable (term p) (productLaw f s N) := by
    intro p
    by_cases hp : p = j
    · have hzero : term p = fun _ : Config N => 0 := by
        funext Z
        simp [term, hp, bareWeight, rieszKernel_zero]
      rw [hzero]
      exact integrable_zero _ _ _
    · exact (hM1w p hp).1
  have hterm_nonneg : ∀ p : Fin N, ∀ Z : Config N, 0 ≤ term p Z := by
    intro p Z
    have hgn := (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (s := s) (N := N) Z).1
    have hD := hDnn Z
    have hK := norm_nonneg (rieszKernel α (position (Z j) - position (Z p)))
    exact mul_nonneg (mul_nonneg (mul_nonneg hgn hD) hK) (hw00 p Z)
  -- domination of the bare term by the sum of the terms
  have hdom : ∀ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredBare α f χ row N flow.Φ s n i j Z C0)) ≤
      ∑ p : Fin N, term p Z := by
    intro Z
    by_cases hG : PredictionGoodRow 1 α T f χ row flow s N Z
    · have hdec := hcidecomp Z hG
      have hgood1 : goodIndRow α T f χ row flow s N Z = 1 := by
        simp [goodIndRow, hG]
      have hsumci : (∑ q : Fin N, ci Z q) ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ) := hcibd Z hG
      have hw_eq : ∀ p : Fin N, p ≠ j →
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z = ci Z p := by
        intro p hp
        unfold bareWeight
        classical
        simp [hp, hsumci]
      have ho := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
      have hsum_nonneg : 0 ≤ ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j) := by
        refine Finset.sum_nonneg fun p _ => ?_
        exact mul_nonneg (hci Z p) (norm_nonneg _)
      have hrew : trpredBare α f χ row N flow.Φ s n i j Z C0 =
          ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j) := hdec
      rw [hrew]
      have hfactor_nonneg : 0 ≤ goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j) := by
        refine mul_nonneg (mul_nonneg (goodIndRow_mem_Icc Z).1 (hDnn Z)) hsum_nonneg
      calc goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)))
          = (1 - transEta χ row N u * switchCij χ row N i j Z) *
              (goodIndRow α T f χ row flow s N Z *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) := by ring
        _ ≤ 1 * (goodIndRow α T f χ row flow s N Z *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) :=
              mul_le_mul_of_nonneg_right ho.2 hfactor_nonneg
        _ = ∑ p : Fin N, term p Z := by
              rw [one_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p = j
              · subst hp
                simp only [term, bareWeight, ite_true, mul_zero]
                simp [wbpKPair, rieszKernel_zero]
              · have hK : wbpKPair α (Z p) (Z j) =
                    ‖rieszKernel α (position (Z j) - position (Z p))‖ := by
                  unfold wbpKPair
                  have hsub : position (Z p) - position (Z j) =
                      -(position (Z j) - position (Z p)) := by abel
                  rw [hsub, rieszKernel_neg, norm_neg]
                simp only [term]
                rw [hw_eq p hp, hK]
                ring
    · have hgood0 : goodIndRow α T f χ row flow s N Z = 0 := by
        simp [goodIndRow, hG]
      rw [hgood0, zero_mul]
      exact Finset.sum_nonneg fun p _ => hterm_nonneg p Z
  -- integral of the majorant
  have hBint : Integrable (fun Z : Config N => ∑ p : Fin N, term p Z)
      (productLaw f s N) :=
    integrable_finset_sum' Finset.univ (fun p _ => hterm_int p)
  have hstep1 : (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredBare α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw f s N)) ≤
      ∫ Z : Config N, (∑ p : Fin N, term p Z) ∂(productLaw f s N) :=
    integral_le_of_pointwise_le hdom
      (fun Z => Finset.sum_nonneg fun p _ => hterm_nonneg p Z) hBint
  have hB_eq : (∫ Z : Config N, (∑ p : Fin N, term p Z) ∂(productLaw f s N)) =
      ∑ p : Fin N, ∫ Z : Config N, term p Z ∂(productLaw f s N) :=
    integral_finsetSum Finset.univ (fun p _ => hterm_int p)
  -- each term is controlled by the weighted `m1` estimate
  have hg_j_zero : (fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j j Z) = fun _ => 0 := by
    funext Z
    unfold bareWeight
    simp
  have hCconst : 0 ≤ Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
      (signA row N + u) ^ (-1 + (row.d : ℝ)) := by
    have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN).le _
    have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
    have hAp : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith [hu.1]) _
    have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
    positivity
  have hterm : ∀ p : Fin N, (∫ Z : Config N, term p Z ∂(productLaw f s N)) ≤
      Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N,
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
          ∂(productLaw f s N) := by
    intro p
    by_cases hp : p = j
    · have hzero : term p = fun _ : Config N => 0 := by
        funext Z
        simp [term, hp, bareWeight]
      rw [hzero, integral_zero, hp, hg_j_zero, integral_zero, mul_zero]
    · exact (hM1w p hp).2
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hterm p)
  -- sum of the weighted integrals
  have hsum_g_int : (∑ p : Fin N,
        ∫ Z : Config N,
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
          ∂(productLaw f s N)) =
      ∫ Z : Config N,
        (∑ p : Fin N, bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
        ∂(productLaw f s N) :=
    (integral_finsetSum Finset.univ (fun p _ => hwint p)).symm
  have hsum_g_bound : (∫ Z : Config N,
        (∑ p : Fin N, bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
        ∂(productLaw f s N)) ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ) := by
    have hconst : Integrable (fun _ : Config N => Cb * (N : ℝ) ^ η0 / (N : ℝ))
        (productLaw f s N) :=
      integrable_const (c := Cb * (N : ℝ) ^ η0 / (N : ℝ))
    have hle := integral_le_of_pointwise_le
      (fun Z : Config N => sum_bareWeight_le ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j Z
        (fun q => hci Z q) hbound0) (fun _ => hbound0) hconst
    rw [integral_const, probReal_univ] at hle
    simpa using hle
  have hpow_eq : (N : ℝ) ^ η0 * (N : ℝ) ^ η0 = (N : ℝ) ^ (2 * η0) := by
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  calc (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              trpredBare α f χ row N flow.Φ s n i j Z C0)) ∂(productLaw f s N))
      ≤ ∫ Z : Config N, (∑ p : Fin N, term p Z) ∂(productLaw f s N) := hstep1
    _ = ∑ p : Fin N, ∫ Z : Config N, term p Z ∂(productLaw f s N) := hB_eq
    _ ≤ ∑ p : Fin N,
          Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            ∫ Z : Config N,
              bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
              ∂(productLaw f s N) := hsum_le
    _ = Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∑ p : Fin N, ∫ Z : Config N,
            bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
            ∂(productLaw f s N) := by rw [Finset.mul_sum]
    _ = Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N,
            (∑ p : Fin N, bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
            ∂(productLaw f s N) := by rw [hsum_g_int]
    _ ≤ Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          (Cb * (N : ℝ) ^ η0 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_g_bound hCconst
    _ = Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
        rw [← hpow_eq]
        field_simp [hNpos.ne']


lemma m7sc_variationSize_nonneg (w : Phase) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ variationSize w u := by
  unfold variationSize
  have h1 : 0 ≤ ‖velocity w‖ := norm_nonneg _
  have h2 : 0 ≤ ‖position w‖ / u := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp
    · positivity
  linarith

lemma m7sc_predictionVerrBare_nonneg
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} {n : ℕ} {i j : Fin N} {Z : Config N}
    {C0 : ℝ} (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    ∀ k ∈ predictionIndexSet i j,
      0 ≤ predictionVerrBare α χ row N Φ s n i j Z C0 k := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun p q => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s p q Z
  let J1 : Fin N → Fin N → ℝ := fun p q => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s p q Z
  have hJ0nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J0 p q := fun p q hp hq =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) Φ s p q Z
  have hJ1nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J1 p q := fun p q hp hq =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) Φ s p q Z
  let v : Fin N → ℝ := fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  have hv0 : ∀ p ∈ I, 0 ≤ v p := fun p hp => by
    unfold v wbpKPair; positivity
  have hsum0 : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p :=
    fun p hp => Finset.sum_nonneg fun r _ => predictionBStarPow_nonneg hJ0nn hv0 r p hp
  have hB20 : 0 ≤ predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p) k :=
    predictionBStar_nonneg hJ1nn hsum0 k hk
  have hB30 : 0 ≤ predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k :=
    predictionBStar_nonneg hJ1nn (predictionBStarPow_nonneg hJ0nn hv0 (n - 1)) k hk
  show 0 ≤ v k + predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p) k +
    C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k
  exact add_nonneg (add_nonneg (hv0 k hk) hB20) (mul_nonneg hC0 hB30)

lemma m7sc_sourceBare_nonneg (α : ℝ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (Z : Config N) :
    0 ≤ sourceBare α i j Z := by
  unfold sourceBare wbpKPair
  positivity

lemma m7sc_softJ_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    0 ≤ softJ α f χ row N flow.Φ s n i j Z C0 := by
  classical
  unfold softJ
  refine Finset.sum_nonneg fun k hk => ?_
  have hJnn : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z :=
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  exact mul_nonneg hJnn (m7sc_predictionVerrSoft_nonneg hrow hN hC0 k hk)

lemma m7sc_trpredSoft_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    0 ≤ trpredSoft α f χ row N flow.Φ s n i j Z C0 := by
  rw [trpredSoft_eq_sourceRow_add_softJ]
  exact add_nonneg (m7sc_sourceRow_nonneg α χ row hN i j Z) (m7sc_softJ_nonneg hrow hN hC0)

lemma m7sc_trpredBare_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    0 ≤ trpredBare α f χ row N flow.Φ s n i j Z C0 := by
  classical
  unfold trpredBare
  refine add_nonneg (m7sc_sourceBare_nonneg α hN i j Z) ?_
  refine Finset.sum_nonneg fun k hk => ?_
  have hJnn : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z :=
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  exact mul_nonneg hJnn (m7sc_predictionVerrBare_nonneg hrow hN hC0 k hk)


lemma m7sc_bareWeight_nonneg {N : ℕ} (ci : Config N → Fin N → ℝ) (bound : ℝ)
    (j p : Fin N) (Z : Config N) (hci : ∀ q, 0 ≤ ci Z q) (hbound : 0 ≤ bound) :
    0 ≤ bareWeight ci bound j p Z :=
  (m7sc_bareWeight_mem_Icc ci bound j p Z hci hbound).1

lemma m7sc_bareWeight_measurable {N : ℕ} (ci : Config N → Fin N → ℝ) (bound : ℝ)
    (j p : Fin N) (hcimeas : ∀ q, Measurable (fun Z : Config N => ci Z q)) :
    Measurable (fun Z : Config N => bareWeight ci bound j p Z) := by
  classical
  have hsum_meas : Measurable (fun Z : Config N => ∑ q : Fin N, ci Z q) :=
    Finset.measurable_sum _ (fun q _ => hcimeas q)
  by_cases hp : p = j
  · have hzero : (fun Z : Config N => bareWeight ci bound j p Z) = fun _ => 0 := by
      funext Z; unfold bareWeight; simp [hp]
    rw [hzero]; exact measurable_const
  · have heq : (fun Z : Config N => bareWeight ci bound j p Z) =
        fun Z => if (∑ q : Fin N, ci Z q) ≤ bound then ci Z p else 0 := by
      funext Z; unfold bareWeight; simp [hp]
    rw [heq]
    exact Measurable.ite (measurableSet_le hsum_meas measurable_const)
      (hcimeas p) measurable_const

lemma m7sc_bareWeight_indep {N : ℕ} (ci : Config N → Fin N → ℝ) (bound : ℝ)
    (j p : Fin N) (hciind : ∀ (W : Config N) (z : Phase) (q : Fin N),
      ci (Function.update W j z) q = ci W q)
    (W : Config N) (z : Phase) :
    bareWeight ci bound j p (Function.update W j z) = bareWeight ci bound j p W := by
  classical
  have hsumind : (∑ q : Fin N, ci (Function.update W j z) q) =
      ∑ q : Fin N, ci W q := by
    refine Finset.sum_congr rfl fun q _ => hciind W z q
  unfold bareWeight
  rw [hsumind]
  by_cases hp : p = j <;> simp [hp, hciind W z p]

end RieszChaos.ProofsB.S11
