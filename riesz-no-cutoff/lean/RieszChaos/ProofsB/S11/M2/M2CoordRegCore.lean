module

public import RieszChaos.ProofsB.S11.M2.M2Coord

/-!
# m2: regularity of the `i`-free error `m2VerrNoIJ`

Nonnegativity, measurability, `i`- and `j`-independence and integrability
of `m2WNoIJ`, `m2DeltaNoIJ` and `m2VerrNoIJ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2WNoIJ_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (i j k : Fin N) (Z : Config N) :
    0 ≤ m2WNoIJ α χ row N lval i j k Z := by
  unfold m2WNoIJ
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun p _ => norm_nonneg _

lemma m2WNoIJ_update_i
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {i j k : Fin N} (hki : k ≠ i) (W : Config N) (z : Phase) :
    m2WNoIJ α χ row N lval i j k (Function.update W i z) =
      m2WNoIJ α χ row N lval i j k W := by
  unfold m2WNoIJ
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpI : p ∈ predictionIndexSet i j := (Finset.mem_erase.mp hp).2
  have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
  rw [Function.update_of_ne hki, Function.update_of_ne hpi]

lemma m2WNoIJ_update_j
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {i j k : Fin N} (hkj : k ≠ j) (W : Config N) (z : Phase) :
    m2WNoIJ α χ row N lval i j k (Function.update W j z) =
      m2WNoIJ α χ row N lval i j k W := by
  unfold m2WNoIJ
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpI : p ∈ predictionIndexSet i j := (Finset.mem_erase.mp hp).2
  have hpj : p ≠ j := (mem_predictionIndexSet.mp hpI).2
  rw [Function.update_of_ne hkj, Function.update_of_ne hpj]

lemma m2WNoIJ_measurable {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun Z : Config N => m2WNoIJ α χ row N lval i j k Z) := by
  classical
  change Measurable (fun Z : Config N =>
    (1 / (N : ℝ)) *
      ∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval
            (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖)
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
  have hker : Measurable (fun Z : Config N =>
      rieszKernel α (position (Z k) - position (Z p))) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      ((continuous_position_phase.comp (continuous_apply k)).sub
        (continuous_position_phase.comp (continuous_apply p))).measurable
  have hq : Measurable (fun Z : Config N =>
      predictionQ α χ row N lval
        (position (Z k) - position (Z p))
        (velocity (Z k) - velocity (Z p))) := by
    have hcontZ : Continuous (fun Z : Config N =>
        (position (Z k) - position (Z p),
          velocity (Z k) - velocity (Z p))) :=
      ((continuous_position_phase.comp (continuous_apply k)).sub
        (continuous_position_phase.comp (continuous_apply p))).prodMk
      ((continuous_velocity_phase.comp (continuous_apply k)).sub
        (continuous_velocity_phase.comp (continuous_apply p)))
    exact ((continuous_predictionQ hχ row N lval).comp hcontZ).measurable
  exact (hker.sub hq).norm

lemma m2DeltaNoIJ_update_i
    {α : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ} {i j k : Fin N}
    (hki : k ≠ i) (Z : Config N) (z : Phase) :
    m2DeltaNoIJ α f s N i j k (Function.update Z i z) =
      m2DeltaNoIJ α f s N i j k Z := by
  unfold m2DeltaNoIJ
  have hsum : (∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
        rieszKernel α (position (Function.update Z i z k) -
          position (Function.update Z i z l))) =
      ∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
        rieszKernel α (position (Z k) - position (Z l)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    rw [Function.update_of_ne hki, Function.update_of_ne hli]
  rw [hsum, Function.update_of_ne hki]

lemma m2DeltaNoIJ_update_j
    {α : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ} {i j k : Fin N}
    (hkj : k ≠ j) (Z : Config N) (z : Phase) :
    m2DeltaNoIJ α f s N i j k (Function.update Z j z) =
      m2DeltaNoIJ α f s N i j k Z := by
  unfold m2DeltaNoIJ
  have hsum : (∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
        rieszKernel α (position (Function.update Z j z k) -
          position (Function.update Z j z l))) =
      ∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
        rieszKernel α (position (Z k) - position (Z l)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    rw [Function.update_of_ne hkj, Function.update_of_ne hlj]
  rw [hsum, Function.update_of_ne hkj]

lemma m2DeltaNoIJ_measurable_norm
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (i j k : Fin N) :
    Measurable (fun Z : Config N => ‖m2DeltaNoIJ α f s N i j k Z‖) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => measurable_fst.comp (measurable_pi_apply l)
  have hfield : Measurable (fun Z : Config N =>
      rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable hbase.toC2 hsprof).comp (hpos k)
  have hterm : ∀ l : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α (position (Z k) - position (Z l))) := fun l =>
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp ((hpos k).sub (hpos l))
  have hsum : Measurable (fun Z : Config N =>
      ∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
        rieszKernel α (position (Z k) - position (Z l))) :=
    Finset.measurable_sum _ fun l _ => hterm l
  have hdelta : Measurable (fun Z : Config N => m2DeltaNoIJ α f s N i j k Z) := by
    unfold m2DeltaNoIJ
    exact (hsum.const_smul ((1 / (N : ℝ)) : ℝ)).sub hfield
  exact hdelta.norm

lemma m2DeltaNoIJ_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) (i j k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    Integrable (fun Z : Config N => ‖m2DeltaNoIJ α f s N i j k Z‖)
      (productLaw f s N) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform hbase hα hα2
  have hΔfull : Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
      (productLaw f s N) := (hΔunif s hsprof N k hs).1
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    wbpKPair_pair_integrable hbase hα hα2 hsprof
  have hpair1 : Integrable (fun Z : Config N => wbpKPair α (Z k) (Z i))
      (productLaw f s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      (measurable_wbpKPair_uncurry α) hKint hki
    rw [productLaw_eq_pi]
    simpa only using h
  have hpair2 : Integrable (fun Z : Config N => wbpKPair α (Z k) (Z j))
      (productLaw f s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      (measurable_wbpKPair_uncurry α) hKint hkj
    rw [productLaw_eq_pi]
    simpa only using h
  have hbound : Integrable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖ +
        ((1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) +
          (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j))) (productLaw f s N) :=
    hΔfull.add ((hpair1.const_mul _).add (hpair2.const_mul _))
  have hmeas : AEStronglyMeasurable
      (fun Z : Config N => ‖m2DeltaNoIJ α f s N i j k Z‖) (productLaw f s N) :=
    (m2DeltaNoIJ_measurable_norm hbase hs N i j k).aestronglyMeasurable
  refine Integrable.mono' hbound hmeas (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact m2DeltaNoIJ_norm_le_full_add (α := α) (f := f) s N i j k Z hki hkj hij

/-- Nonnegativity of `m2VerrNoIJ`. -/
lemma m2VerrNoIJ_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    0 ≤ m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k := by
  classical
  set I := predictionIndexSet i j
  set J0 := predictionJMatrix row N (signB row N) flow.Φ s Z
  set J1 := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
  have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
  let Wb : Fin N → ℝ := fun p => m2WNoIJ α χ row N (signB row N) i j p Z
  let Wbp : Fin N → ℝ := fun p => m2WNoIJ α χ row N (signBPrime row N) i j p Z
  let Δ : Fin N → ℝ := fun p => ‖m2DeltaNoIJ α f s N i j p Z‖
  have hWb0 : ∀ p ∈ I, 0 ≤ Wb p := fun p _ => m2WNoIJ_nonneg _ _ _ _ _ i j p Z
  have hWbp0 : ∀ p ∈ I, 0 ≤ Wbp p := fun p _ => m2WNoIJ_nonneg _ _ _ _ _ i j p Z
  have hΔ0 : ∀ p ∈ I, 0 ≤ Δ p := fun p _ => norm_nonneg _
  have hsum0 : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r Wb p := by
    intro p hp
    exact Finset.sum_nonneg fun r _ => predictionBStarPow_nonneg hJ0nn hWb0 r p hp
  have h1 : 0 ≤ predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k :=
    predictionBStar_nonneg hJ1nn hsum0 k hk
  have h2 : 0 ≤ C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k :=
    mul_nonneg hC0 (predictionBStar_nonneg hJ1nn
      (fun p hp => predictionBStarPow_nonneg hJ0nn hΔ0 (n - 1) p hp) k hk)
  have hWbpk : 0 ≤ Wbp k := hWbp0 k hk
  have : m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k =
      Wbp k + predictionBStar J1 I
          (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k +
        C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := rfl
  linarith

/-- Measurability of `m2VerrNoIJ` in `Z`. -/
lemma m2VerrNoIJ_measurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (C0 : ℝ)
    (k : Fin N) :
    Measurable (fun Z : Config N =>
      m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signBPrime row N) i j p Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖m2DeltaNoIJ α f s N i j p Z‖
  have hJ0 : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1 : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  have hWb : ∀ p : Fin N, Measurable (fun Z : Config N => Wb Z p) := fun p =>
    m2WNoIJ_measurable hχ row N (signB row N) i j p
  have hWbp : ∀ p : Fin N, Measurable (fun Z : Config N => Wbp Z p) := fun p =>
    m2WNoIJ_measurable hχ row N (signBPrime row N) i j p
  have hD : ∀ p : Fin N, Measurable (fun Z : Config N => D Z p) := fun p =>
    m2DeltaNoIJ_measurable_norm hbase hs N i j p
  have hpowWb : ∀ r : ℕ, ∀ q : Fin N, Measurable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (Wb Z) q) := fun r =>
    m2_measurable_BStarPow (I := I) (J := J0) (v := Wb) hJ0 hWb r
  have hsumM : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (Wb Z) p) := fun p =>
    Finset.measurable_sum _ fun r _ => hpowWb r p
  have hB1 := m2_measurable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (Wb Z) p) hJ1 hsumM k
  have hpowD := m2_measurable_BStarPow (I := I) (J := J0) (v := D) hJ0 hD (n - 1)
  have hBt := m2_measurable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (D Z) p)
    hJ1 (fun p => hpowD p) k
  have hfull : Measurable (fun Z : Config N =>
      Wbp Z k + predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (Wb Z) p) k +
        C0 * predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (D Z)) k) :=
    ((hWbp k).add hB1).add (hBt.const_mul C0)
  exact hfull


end RieszChaos.ProofsB.S11.M2
