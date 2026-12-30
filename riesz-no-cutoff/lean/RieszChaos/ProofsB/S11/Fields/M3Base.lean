module

public import RieszChaos.ProofsB.S11.Fields.SoftRegular
public import RieszChaos.ProofsB.S11.Fields.TinyDelta

/-!
# m3 S11 integrability: base helpers

Local copies of the small `S11Aux`/`S11Terms` helpers (the unbuilt `S11Det`
artifact is not imported) plus measurability of `switchCij` and nonnegativity
of the bare pieces.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Elementary indicator and interval-integrability helpers -/

lemma m3_goodInd_mem_Icc {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (Z : Config N) :
    0 ≤ goodInd α T f χ flow s N Z ∧ goodInd α T f χ flow s N Z ≤ 1 := by
  unfold goodInd
  split_ifs <;> norm_num

lemma m3_goodInd_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z}) :
    Measurable (goodInd α T f χ flow s N) := by
  classical
  unfold goodInd
  exact Measurable.ite hmeas measurable_const measurable_const

lemma m3_intervalIntegrable_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hC : 0 ≤ C) (hbound : ∀ᵐ u ∂volume.restrict (Set.Ioc a b), ‖f u‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_Ioc_lt_top.ne
  exact Integrable.of_bound hf C hbound

lemma m3_derivFactor_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : 0 ≤ u) (Y : Pos) :
    0 ≤ derivFactor row N u Y := by
  unfold derivFactor truncKernel
  have hA : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have h3 : 0 ≤ (signA row N + ‖Y‖) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg (by linarith [norm_nonneg Y]) _
  have h2 : 0 ≤ (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) :=
    Real.rpow_nonneg (by linarith [norm_nonneg Y]) _
  have ht3 : 0 ≤ (signA row N + ‖Y‖) ^ (-3 + (row.d : ℝ)) *
      (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) := by
    split_ifs <;> simp [h3]
  have ht2 : 0 ≤ (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) *
      (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) := by
    split_ifs <;> simp [h2]
  exact add_nonneg (mul_nonneg hu ht3) ht2

lemma m3_oneMinus_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (i j : Fin N) (Z : Config N) :
    0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z ∧
      1 - transEta χ row N u * switchCij χ row N i j Z ≤ 1 := by
  have hη := transEta_mem_Icc (χ := χ) hχ row hN hu0
  have hC := switchCij_mem_Icc hχ row hN i j Z
  constructor <;> nlinarith

/-! ## Nonnegativity of the bare pieces -/

lemma m3_sourceBare_nonneg (α : ℝ) {N : ℕ} (i j : Fin N) (Z : Config N) :
    0 ≤ sourceBare α i j Z := by
  unfold sourceBare wbpKPair
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · positivity
  exact mul_nonneg hN (norm_nonneg _)

lemma m3_predictionVerrBare_nonneg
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
  have hJ0nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J0 p q := fun p q _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) Φ s p q Z
  have hJ1nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J1 p q := fun p q _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) Φ s p q Z
  let v : Fin N → ℝ := fun p => (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  have hv0 : ∀ p ∈ I, 0 ≤ v p := fun p _ => by
    unfold v wbpKPair
    have hN' : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    exact mul_nonneg hN' (norm_nonneg _)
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

lemma m3_trpredBare_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    0 ≤ trpredBare α f χ row N flow.Φ s n i j Z C0 := by
  classical
  unfold trpredBare
  refine add_nonneg (m3_sourceBare_nonneg α i j Z) ?_
  refine Finset.sum_nonneg fun k hk => ?_
  have hJnn : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z :=
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  exact mul_nonneg hJnn (m3_predictionVerrBare_nonneg hrow hN hC0 k hk)

lemma m3_trpredBare_nonneg_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    ∀ Z : Config N, 0 ≤ trpredBare α f χ row N flow.Φ s n i j Z C0 :=
  fun Z => m3_trpredBare_nonneg (flow := flow) (n := n) (s := s)
    (i := i) (j := j) (Z := Z) hrow hN hC0

/-! ## Measurability of `switchCij` from the explicit quadratic formula -/

lemma m3_measurable_switchCij {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Measurable (fun Z : Config N => switchCij χ row N i j Z) := by
  classical
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => (continuous_fst.measurable).comp (measurable_pi_apply l)
  have hvel : ∀ l : Fin N, Measurable (fun Z : Config N => velocity (Z l)) :=
    fun l => (continuous_snd.measurable).comp (measurable_pi_apply l)
  have hY : Measurable (fun Z : Config N => position (Z i) - position (Z j)) :=
    (hpos i).sub (hpos j)
  have hW : Measurable (fun Z : Config N => velocity (Z i) - velocity (Z j)) :=
    (hvel i).sub (hvel j)
  have hθ : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN (signB_pos' row hN)
  have hR : Measurable (fun Z : Config N =>
      predictionRadius row N (signB row N) (velocity (Z i) - velocity (Z j))) :=
    (contDiff_predictionRadius row N (signB row N) hθ).continuous.measurable.comp hW
  have hS : Measurable (fun Z : Config N =>
      switchMinimum row N (position (Z i) - position (Z j))
        (velocity (Z i) - velocity (Z j))) := by
    have heq : (fun Z : Config N =>
        switchMinimum row N (position (Z i) - position (Z j))
          (velocity (Z i) - velocity (Z j))) =
        fun Z : Config N =>
          ‖position (Z i) - position (Z j)‖ ^ 2 /
              predictionRadius row N (signB row N)
                  (velocity (Z i) - velocity (Z j)) ^ 2 -
            ⟪position (Z i) - position (Z j),
                velocity (Z i) - velocity (Z j)⟫_ℝ ^ 2 * signm row N ^ 2 /
              (predictionRadius row N (signB row N)
                  (velocity (Z i) - velocity (Z j)) ^ 2 *
                (‖velocity (Z i) - velocity (Z j)‖ ^ 2 * signm row N ^ 2 +
                  predictionRadius row N (signB row N)
                    (velocity (Z i) - velocity (Z j)) ^ 2)) := by
      funext Z
      simpa using switchMinimum_eq (row := row) (N := N) hN
        (position (Z i) - position (Z j)) (velocity (Z i) - velocity (Z j))
    rw [heq]
    have hnormY : Measurable (fun Z : Config N =>
        ‖position (Z i) - position (Z j)‖ ^ 2) := (hY.norm).pow_const 2
    have hnormW : Measurable (fun Z : Config N =>
        ‖velocity (Z i) - velocity (Z j)‖ ^ 2) := (hW.norm).pow_const 2
    have hinner : Measurable (fun Z : Config N =>
        ⟪position (Z i) - position (Z j),
          velocity (Z i) - velocity (Z j)⟫_ℝ ^ 2) :=
      (hY.inner hW).pow_const 2
    have hR2 : Measurable (fun Z : Config N =>
        predictionRadius row N (signB row N)
          (velocity (Z i) - velocity (Z j)) ^ 2) := hR.pow_const 2
    exact (hnormY.div hR2).sub
      ((hinner.mul measurable_const).div
        (hR2.mul ((hnormW.mul measurable_const).add hR2)))
  have hsw : ∀ k l : Fin N, Measurable (fun Z : Config N =>
      switchC χ row N (Z k) (Z l)) := by
    intro k l
    have hpair : Measurable (fun Z : Config N => (Z k, Z l)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply l)
    have hSm : Measurable (fun Z : Config N =>
        switchMinimum row N (position (Z k) - position (Z l))
          (velocity (Z k) - velocity (Z l))) := by
      -- same quadratic formula argument
      have hY' : Measurable (fun Z : Config N => position (Z k) - position (Z l)) :=
        (hpos k).sub (hpos l)
      have hW' : Measurable (fun Z : Config N => velocity (Z k) - velocity (Z l)) :=
        (hvel k).sub (hvel l)
      have hR' : Measurable (fun Z : Config N =>
          predictionRadius row N (signB row N) (velocity (Z k) - velocity (Z l))) :=
        (contDiff_predictionRadius row N (signB row N) hθ).continuous.measurable.comp hW'
      have heq : (fun Z : Config N =>
          switchMinimum row N (position (Z k) - position (Z l))
            (velocity (Z k) - velocity (Z l))) =
          fun Z : Config N =>
            ‖position (Z k) - position (Z l)‖ ^ 2 /
                predictionRadius row N (signB row N)
                    (velocity (Z k) - velocity (Z l)) ^ 2 -
              ⟪position (Z k) - position (Z l),
                  velocity (Z k) - velocity (Z l)⟫_ℝ ^ 2 * signm row N ^ 2 /
                (predictionRadius row N (signB row N)
                    (velocity (Z k) - velocity (Z l)) ^ 2 *
                  (‖velocity (Z k) - velocity (Z l)‖ ^ 2 * signm row N ^ 2 +
                    predictionRadius row N (signB row N)
                      (velocity (Z k) - velocity (Z l)) ^ 2)) := by
        funext Z
        simpa using switchMinimum_eq (row := row) (N := N) hN
          (position (Z k) - position (Z l)) (velocity (Z k) - velocity (Z l))
      rw [heq]
      have hnormY : Measurable (fun Z : Config N =>
          ‖position (Z k) - position (Z l)‖ ^ 2) := (hY'.norm).pow_const 2
      have hnormW : Measurable (fun Z : Config N =>
          ‖velocity (Z k) - velocity (Z l)‖ ^ 2) := (hW'.norm).pow_const 2
      have hinner : Measurable (fun Z : Config N =>
          ⟪position (Z k) - position (Z l),
            velocity (Z k) - velocity (Z l)⟫_ℝ ^ 2) :=
        (hY'.inner hW').pow_const 2
      have hR2 : Measurable (fun Z : Config N =>
          predictionRadius row N (signB row N)
            (velocity (Z k) - velocity (Z l)) ^ 2) := hR'.pow_const 2
      exact (hnormY.div hR2).sub
        ((hinner.mul measurable_const).div
          (hR2.mul ((hnormW.mul measurable_const).add hR2)))
    have harg : Measurable (fun Z : Config N =>
        (1 / 4 : ℝ) * switchMinimum row N (position (Z k) - position (Z l))
          (velocity (Z k) - velocity (Z l))) := measurable_const.mul hSm
    have hnonneg : ∀ Z : Config N, 0 ≤
        (1 / 4 : ℝ) * switchMinimum row N (position (Z k) - position (Z l))
          (velocity (Z k) - velocity (Z l)) := fun Z =>
      mul_nonneg (by norm_num) (switchMinimum_nonneg' hN _ _)
    have hfun : (fun Z : Config N => switchC χ row N (Z k) (Z l)) =
        fun Z : Config N => smoothExtend χ
          ((1 / 4 : ℝ) * switchMinimum row N (position (Z k) - position (Z l))
            (velocity (Z k) - velocity (Z l))) := by
      funext Z
      unfold switchC
      rw [smoothExtend_eq_chi_of_nonneg hχ (hnonneg Z)]
    rw [hfun]
    exact (contDiff_smoothExtend hχ).continuous.measurable.comp harg
  unfold switchCij
  refine measurable_const.sub ?_
  exact Finset.measurable_prod (predictionIndexSet i j) fun k _ =>
    (measurable_const.sub (hsw i k)).mul (measurable_const.sub (hsw j k))

end RieszChaos.ProofsB.S11
