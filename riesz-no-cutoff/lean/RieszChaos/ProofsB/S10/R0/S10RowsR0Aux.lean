module

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.S9.MicJExpect
public import RieszChaos.ProofsB.S2.S2StatementsProved
public import RieszChaos.ProofsB.S1.Results
public import RieszChaos.Proofs.BeApplyCent

/-!
# S10 row bounds at `r = 0`: auxiliary lemmas

Pointwise comparison of `predictionQ` and `rieszKernel`, measurability of
`predictionJKernel` and `predictionJ`, marginal identities of the product law
for pair and triple evaluations, and pointwise boundedness of `predictionJ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma continuous_position_phase : Continuous (position : Phase → Pos) := by
  unfold position; exact continuous_fst

lemma continuous_velocity_phase : Continuous (velocity : Phase → Pos) := by
  unfold velocity; exact continuous_snd

lemma continuous_position_prod : Continuous (fun q : Phase × Phase => position q.1 - position q.2) :=
  (continuous_position_phase.comp continuous_fst).sub
    (continuous_position_phase.comp continuous_snd)

lemma continuous_velocity_prod : Continuous (fun q : Phase × Phase => velocity q.1 - velocity q.2) :=
  (continuous_velocity_phase.comp continuous_fst).sub
    (continuous_velocity_phase.comp continuous_snd)

/-! ## Norm of the Riesz kernel -/

lemma norm_rieszKernel_eq_rpow {α : ℝ} (hα : IsRieszExponent α) (Y : Pos) :
    ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := by
  by_cases hY : Y = 0
  · subst hY
    rw [rieszKernel_zero, norm_zero]
    exact (Real.zero_rpow (by linarith [hα.pos] : -α ≠ 0)).symm
  · exact norm_rieszKernel α hY

/-- Pointwise control of the cutoff difference by the bare Riesz kernel:
`|Q_l - K| ≤ (1 + C) |K|`. -/
lemma predictionQ_sub_rieszKernel_le {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
        C * ‖rieszKernel α Y‖ := by
  obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le hα hχ row hd hN hl hlh
  refine ⟨C + 1, by linarith, fun Y W => ?_⟩
  have htri : ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
      ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := norm_sub_le _ _
  rw [norm_rieszKernel_eq_rpow hα Y] at htri ⊢
  calc ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖
      ≤ C * ‖Y‖ ^ (-α) + ‖Y‖ ^ (-α) := htri.trans (add_le_add (hC Y W) le_rfl)
    _ = (C + 1) * ‖Y‖ ^ (-α) := by ring

/-! ## Bridge to the S9 `J` notation and pointwise boundedness -/

lemma predictionJKernel_eq_s9 (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernel row N lval Φ s z z' =
      ∫ u in (0 : ℝ)..(signH row N), predictionJBracket row N lval Φ s z z' u := rfl

lemma predictionJ_eq_s9 (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionJ row N lval Φ s i k Z =
      RieszChaos.predictionJ 1 row N lval Φ s i k Z := by
  unfold predictionJ RieszChaos.predictionJ RieszChaos.predictionJAt
  by_cases hik : i = k
  · simp [hik]
  · simp only [hik, ite_false, predictionJKernel_eq_s9]

/-- Pointwise deterministic comparison `J^l_{ik} ≤ 65 H^l_{ik}` in the
`predictionJ` normalisation of `S10Defs`. -/
lemma predictionJ_le_predictionHPair {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hframe : IsVlasovFrame α T f flow.Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (i k : Fin N) (Z : Config N) :
    predictionJ row N lval flow.Φ s i k Z ≤
      65 * predictionHPair row N lval flow.Φ s (Z i) (Z k) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  unfold predictionJ
  by_cases hik : i = k
  · simp only [hik, ite_true]
    exact mul_nonneg (by norm_num) (predictionHPair_nonneg row hN hlpos flow.Φ s _ _)
  · simp only [hik, ite_false]
    have h := predictionJAt_le_predictionHAt flow hframe hrow hN (C := 1)
      (by norm_num) hlval s hs (Z i) (Z k)
    simpa [RieszChaos.predictionJAt, predictionJKernel_eq_s9, predictionHAt,
      predictionHPair] using h


/-! ## Pointwise boundedness and measurability of `W^{l,-j}` -/

lemma predictionJ_le_const {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hframe : IsVlasovFrame α T f flow.Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (i k : Fin N) (Z : Config N) :
    predictionJ row N lval flow.Φ s i k Z ≤
      65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have h1 := predictionJ_le_predictionHPair hframe hs row hrow hN hlval i k Z
  have h2 := predictionHPair_le_Mbar row hrow hN hlpos hlh flow.Φ s (Z i) (Z k)
  calc predictionJ row N lval flow.Φ s i k Z
      ≤ 65 * predictionHPair row N lval flow.Φ s (Z i) (Z k) := h1
    _ ≤ 65 * ((signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 65 * (signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by ring

lemma predictionJMatrix_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (Z : Config N) (k p : Fin N) :
    0 ≤ predictionJMatrix row N lval flow.Φ s Z k p := by
  exact predictionJ_nonneg hrow hN hlval flow.Φ s k p Z

lemma measurable_predictionWNoJ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (i j k : Fin N) :
    Measurable (fun Z : Config N =>
      predictionWNoJ α χ row N lval i j k Z) := by
  have hQmeas : Measurable (fun q : Phase × Phase =>
      predictionQ α χ row N lval
        (position q.1 - position q.2) (velocity q.1 - velocity q.2)) := by
    have hcont : Continuous (fun q : Phase × Phase =>
        (position q.1 - position q.2, velocity q.1 - velocity q.2)) :=
      continuous_position_prod.prodMk continuous_velocity_prod
    have hcomp : Continuous (fun q : Phase × Phase =>
        predictionQ α χ row N lval
          (position q.1 - position q.2) (velocity q.1 - velocity q.2)) :=
      (continuous_predictionQ hχ row N lval).comp hcont
    exact hcomp.measurable
  have hKmeas : Measurable (fun q : Phase × Phase =>
      ‖rieszKernel α (position q.1 - position q.2)‖) := by
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp continuous_position_prod.measurable).norm
  have hterm : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ‖rieszKernel α (position (Z k) - position (Z p)) -
        predictionQ α χ row N lval
          (position (Z k) - position (Z p))
          (velocity (Z k) - velocity (Z p))‖) := by
    intro p
    have hpair : Measurable (fun Z : Config N => (Z k, Z p)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply p)
    have hdiff : Measurable (fun Z : Config N =>
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval
            (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖) := by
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
    exact hdiff
  have hsum : Measurable (fun Z : Config N =>
      ∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval
            (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖) :=
    Finset.measurable_sum _ (fun p _ => hterm p)
  have hbare : Measurable (fun Z : Config N =>
      ‖rieszKernel α (position (Z k) - position (Z i))‖) := by
    have h : Measurable (fun Z : Config N =>
        rieszKernel α (position (Z k) - position (Z i))) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
        ((continuous_position_phase.comp (continuous_apply k)).sub
          (continuous_position_phase.comp (continuous_apply i))).measurable
    exact h.norm
  unfold predictionWNoJ
  exact (hsum.add hbare).const_mul (1 / (N : ℝ))

/-! ## Measurability of the kernel and the `J` matrix entries -/

lemma measurable_predictionJBracket_phasepair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) :
    Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionJBracket row N lval flow.Φ s p.2.1 p.2.2 p.1) := by
  have hrel := measurable_independentRel_phasepair (flow := flow) (s := s)
  have hpair : Measurable (fun p : ℝ × (Phase × Phase) =>
      (position (independentRel flow.Φ s p.1 p.2.1 p.2.2),
       velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  have hM : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionM row N lval
        (position (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (measurable_predictionM row N lval).comp hpair
  have hY : Measurable (fun p : ℝ × (Phase × Phase) =>
      position (independentRel flow.Φ s p.1 p.2.1 p.2.2)) :=
    measurable_fst.comp hpair
  have hW : Measurable (fun p : ℝ × (Phase × Phase) =>
      velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) :=
    measurable_snd.comp hpair
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (contDiff_predictionRadius row N lval hθ).continuous.measurable.comp hW
  have hρ : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRho row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (contDiff_predictionRho row N lval hθ).continuous.measurable.comp hW
  have hset : MeasurableSet {p : ℝ × (Phase × Phase) |
      ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
        3 * predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))} :=
    measurableSet_le hY.norm (measurable_const.mul hB)
  have hind : Measurable (fun p : ℝ × (Phase × Phase) =>
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0)) :=
    Measurable.ite hset measurable_const measurable_const
  have hpow : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ))) :=
    hB.pow_const _
  have hden : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRho row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) *
        predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ))) :=
    hρ.mul hpow
  have hterm : Measurable (fun p : ℝ × (Phase × Phase) =>
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0) /
        (predictionRho row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ)))) :=
    hind.div hden
  have hsum := (measurable_fst.mul hM).add hterm
  convert hsum using 1
  ext p
  rfl

lemma measurable_predictionJKernel_phasepair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) :
    Measurable (fun q : Phase × Phase =>
      predictionJKernel row N lval flow.Φ s q.1 q.2) := by
  have hjoint := measurable_predictionJBracket_phasepair (flow := flow) (s := s)
    (row := row) (N := N) hN hl
  have hint := measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (q : Phase × Phase) =>
      predictionJBracket row N lval flow.Φ s q.1 q.2 r) hjoint
  have hmap : Measurable (fun q : Phase × Phase => (signH row N, q)) :=
    measurable_const.prodMk measurable_id
  have hcomp := hint.comp hmap
  exact hcomp

lemma measurable_predictionJMatrix_entry {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) (k p : Fin N) :
    Measurable (fun Z : Config N =>
      predictionJMatrix row N lval flow.Φ s Z k p) := by
  have hker := measurable_predictionJKernel_phasepair (flow := flow) (s := s)
    (row := row) (N := N) hN hl
  have hpair : Measurable (fun Z : Config N => (Z k, Z p)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply p)
  have hcomp := hker.comp hpair
  unfold predictionJMatrix predictionJ
  by_cases hkp : k = p
  · simp only [hkp, ite_true]
    exact measurable_const
  · simp only [hkp, ite_false]
    exact hcomp.const_mul (1 / (N : ℝ))

end RieszChaos.ProofsB.S10
