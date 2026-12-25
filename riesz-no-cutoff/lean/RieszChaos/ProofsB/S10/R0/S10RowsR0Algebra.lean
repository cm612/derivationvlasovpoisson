module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Pair

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Measure-theoretic helper: the Vlasov measure is atomless -/

lemma vlasovMeasure_ae_ne (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) :
    ∀ᵐ w ∂(vlasovMeasure f s), w ≠ z := by
  have hvol : NullSingletonClass (volume : Measure Phase) :=
    Measure.IsAddHaarMeasure.nullSingletonClass (volume : Measure Phase)
  have : NullSingletonClass (volume : Measure Phase) := hvol
  have : NullSingletonClass (vlasovMeasure f s) :=
    MeasureTheory.nullSingletonClass_withDensity (fun z : Phase => ENNReal.ofReal (f s z))
  exact MeasureTheory.Measure.ae_ne (vlasovMeasure f s) z

lemma vlasovMeasure_singleton (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) :
    vlasovMeasure f s {z} = 0 := by
  have hvol : NullSingletonClass (volume : Measure Phase) :=
    Measure.IsAddHaarMeasure.nullSingletonClass (volume : Measure Phase)
  have : NullSingletonClass (volume : Measure Phase) := hvol
  have : NullSingletonClass (vlasovMeasure f s) :=
    MeasureTheory.nullSingletonClass_withDensity (fun z : Phase => ENNReal.ofReal (f s z))
  exact MeasureTheory.measure_singleton z

/-! ## Algebraic expansion of the mean row -/

lemma predictionRowMean_BStar_eq_two_sum {N : ℕ}
    (I : Finset (Fin N)) (J : Fin N → Fin N → ℝ) (W : Fin N → ℝ)
    (hsym : ∀ k p, J k p = J p k) :
    predictionRowMean I (fun k => predictionBStar J I W k) =
      (2 / (N : ℝ)) * ∑ k ∈ I, ∑ p ∈ I, J k p * W k := by
  classical
  have hexp : ∀ k ∈ I, predictionBStar J I W k =
      (∑ p ∈ I, J k p * W k) + ∑ p ∈ I, J k p * W p := by
    intro k hk
    unfold predictionBStar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    ring
  have hA : ∑ k ∈ I, ∑ p ∈ I, J k p * W k =
      ∑ k ∈ I, (∑ p ∈ I, J k p) * W k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_mul]
  have hB : ∑ k ∈ I, ∑ p ∈ I, J k p * W p =
      ∑ k ∈ I, (∑ p ∈ I, J k p) * W k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsym k p]
  unfold predictionRowMean
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, hA, hB]
  ring

lemma predictionRowMean_BStar_W_expanded {N : ℕ}
    (I : Finset (Fin N)) (J D B : Fin N → Fin N → ℝ) (W : Fin N → ℝ)
    (hsym : ∀ k p, J k p = J p k)
    (hW : ∀ k, W k = (1 / (N : ℝ)) * ((∑ q ∈ I.erase k, D k q) + B k k))
    (hN : (N : ℝ) ≠ 0) :
    predictionRowMean I (fun k => predictionBStar J I W k) =
      (2 / ((N : ℝ) ^ 2)) *
        ((∑ k ∈ I, ∑ p ∈ I, ∑ q ∈ I.erase k, J k p * D k q) +
          (∑ k ∈ I, ∑ p ∈ I, J k p * B k k)) := by
  classical
  rw [predictionRowMean_BStar_eq_two_sum I J W hsym]
  have hinner : ∀ k ∈ I, ∑ p ∈ I, J k p * W k =
      (1 / (N : ℝ)) *
        ((∑ p ∈ I, ∑ q ∈ I.erase k, J k p * D k q) +
          (∑ p ∈ I, J k p * B k k)) := by
    intro k hk
    calc ∑ p ∈ I, J k p * W k
        = ∑ p ∈ I, (1 / (N : ℝ)) *
            ((∑ q ∈ I.erase k, J k p * D k q) + J k p * B k k) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hW k]
          have hdist : J k p * ((∑ q ∈ I.erase k, D k q) + B k k) =
              (∑ q ∈ I.erase k, J k p * D k q) + J k p * B k k := by
            rw [mul_add, Finset.mul_sum]
          rw [← mul_assoc, mul_comm (J k p) (1 / (N : ℝ)), mul_assoc, hdist]
      _ = (1 / (N : ℝ)) *
            ((∑ p ∈ I, ∑ q ∈ I.erase k, J k p * D k q) +
              ∑ p ∈ I, J k p * B k k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
  field_simp

lemma sum_I_mul_const_eq {N : ℕ} (I : Finset (Fin N)) (J : Fin N → Fin N → ℝ)
    {k q : Fin N} (hk : k ∈ I) (hq : q ∈ I) (hkq : k ≠ q) (hdiag : J k k = 0)
    (c : ℝ) :
    ∑ p ∈ I, J k p * c =
      J k q * c + ∑ p ∈ (I.erase q).erase k, J k p * c := by
  classical
  have hk_in : k ∈ I.erase q := Finset.mem_erase.mpr ⟨hkq, hk⟩
  conv_lhs => rw [← Finset.insert_erase hq]
  rw [Finset.sum_insert (Finset.notMem_erase q I)]
  conv_lhs => rw [show I.erase q = insert k ((I.erase q).erase k) from
    (Finset.insert_erase hk_in).symm]
  rw [Finset.sum_insert (Finset.notMem_erase k (I.erase q))]
  rw [hdiag]
  ring

lemma sum_triple_split {N : ℕ} (I : Finset (Fin N)) (J D : Fin N → Fin N → ℝ)
    (hdiag : ∀ k, J k k = 0) :
    (∑ k ∈ I, ∑ p ∈ I, ∑ q ∈ I.erase k, J k p * D k q) =
      (∑ k ∈ I, ∑ q ∈ I.erase k, J k q * D k q) +
        (∑ k ∈ I, ∑ q ∈ I.erase k,
          ∑ p ∈ (I.erase q).erase k, J k p * D k q) := by
  classical
  have hstep : ∀ k ∈ I,
      ∑ p ∈ I, ∑ q ∈ I.erase k, J k p * D k q =
        (∑ q ∈ I.erase k, J k q * D k q) +
          ∑ q ∈ I.erase k, ∑ p ∈ (I.erase q).erase k, J k p * D k q := by
    intro k hk
    rw [Finset.sum_comm]
    have hsplit : ∀ q ∈ I.erase k,
        ∑ p ∈ I, J k p * D k q =
          J k q * D k q + ∑ p ∈ (I.erase q).erase k, J k p * D k q := by
      intro q hq
      have hqI : q ∈ I := (Finset.mem_erase.mp hq).2
      have hkq : k ≠ q := (Finset.mem_erase.mp hq).1.symm
      exact sum_I_mul_const_eq I J hk hqI hkq (hdiag k) (D k q)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]

/-! ## Measurability and non-negativity of the mean row -/

lemma predictionWNoJ_nonneg {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    0 ≤ predictionWNoJ α χ row N lval i j k Z := by
  unfold predictionWNoJ
  have hsum : 0 ≤ ∑ p ∈ (predictionIndexSet i j).erase k,
      ‖rieszKernel α (position (Z k) - position (Z p)) -
        predictionQ α χ row N lval
          (position (Z k) - position (Z p))
          (velocity (Z k) - velocity (Z p))‖ :=
    Finset.sum_nonneg fun p hp => norm_nonneg _
  have hbare : 0 ≤ ‖rieszKernel α (position (Z k) - position (Z i))‖ := norm_nonneg _
  have hcoef : 0 ≤ (1 / (N : ℝ)) := by positivity
  positivity

lemma measurable_predictionRowMean_BStar {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    (row : ScalesRow) (N : ℕ) {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval)
    (i j : Fin N) :
    Measurable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)) := by
  classical
  have hJ : ∀ k p : Fin N, Measurable (fun Z : Config N =>
      predictionJMatrix row N lval flow.Φ s Z k p) :=
    fun k p => measurable_predictionJMatrix_entry flow s row N hN hl k p
  have hW : ∀ p : Fin N, Measurable (fun Z : Config N =>
      predictionWNoJ α χ row N (signB row N) i j p Z) :=
    fun p => measurable_predictionWNoJ hχ row N (signB row N) i j p
  have hB : ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k) := by
    intro k
    unfold predictionBStar
    refine Finset.measurable_sum _ fun p hp => ?_
    exact (hJ k p).mul ((hW k).add (hW p))
  unfold predictionRowMean
  exact (Finset.measurable_sum _ fun k hk => hB k).const_mul (1 / (N : ℝ))

lemma predictionRowMean_BStar_nonneg {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow)
    (hrow : IsSignScaleRow row)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (i j : Fin N) (Z : Config N) :
    0 ≤ predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k) := by
  classical
  unfold predictionRowMean
  have hB : ∀ k ∈ predictionIndexSet i j,
      0 ≤ predictionBStar (predictionJMatrix row N lval flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k := by
    intro k hk
    refine predictionBStar_nonneg ?_ ?_ k hk
    · intro k' p hk' hp
      exact predictionJMatrix_nonneg s row hrow hN hlval Z k' p
    · intro p hp
      exact predictionWNoJ_nonneg row N (signB row N) i j p Z
  exact mul_nonneg (by positivity) (Finset.sum_nonneg hB)

end RieszChaos.ProofsB.S10
