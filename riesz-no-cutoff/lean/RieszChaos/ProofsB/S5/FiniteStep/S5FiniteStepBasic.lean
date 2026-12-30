module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- Initial normalization for the scaled tested family: at time `0` it is the identity. -/
lemma scaledPath_testedFamily_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) (i j start : Fin N) (Z : Config N) (t : ℕ) (z : Phase) :
    scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row Φ n s N i j start Z t) 0 z = z := by
  have hb : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
  have hh : signH row N ≠ 0 := (signH_pos'' row hN).ne'
  unfold scaledPath
  simp only [testedFamily]
  rw [testedPath_zero hΦ hs χ row n N i j start t
    (Function.update Z start (unscalePhase (signBPrime row N) (signH row N) z))]
  simp only [Function.update_self]
  exact scalePhase_unscalePhase hb hh z

/-- Unconditional continuity in time of the background iterates. -/
lemma continuousOn_backgroundPath_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j : Fin N) (Z : Config N) :
    ∀ t : ℕ, ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => backgroundPath α χ row Φ n s N i j t k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  intro t
  induction t with
  | zero =>
      intro k
      simpa [backgroundPath] using
        continuousOn_independentPath hΦ hs hT hhle (Z k)
  | succ t ih =>
      intro k
      by_cases hk : k ∈ predictionIndexSet i j
      · let lval : ℝ := if (t + 1 = n) then signBPrime row N else signB row N
        let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
          predictionQ α χ row N lval
            (position (backgroundPath α χ row Φ n s N i j t k r Z -
              backgroundPath α χ row Φ n s N i j t p' r Z))
            (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
              backgroundPath α χ row Φ n s N i j t p' r Z))
        have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) (signH row N)) := by
          refine continuousOn_smul_const_fun ?_ ((N : ℝ)⁻¹)
          refine continuousOn_finsetSum _ (fun p' _ => ?_)
          have hk' : ContinuousOn
              (fun r : ℝ => backgroundPath α χ row Φ n s N i j t k r Z)
              (Set.Icc (0 : ℝ) (signH row N)) := ih k
          have hp' : ContinuousOn
              (fun r : ℝ => backgroundPath α χ row Φ n s N i j t p' r Z)
              (Set.Icc (0 : ℝ) (signH row N)) := ih p'
          exact continuousOn_predictionQ_comp hχ (hk'.sub hp')
        have hcont := continuousOn_integralUpdate rhs (Z k) hhpos.le hrhs
        refine hcont.congr ?_
        intro r hr
        simpa [rhs, lval] using (backgroundPath_succ_eq_of_mem (α := α) (n := n)
          (s := s) (Φ := Φ) χ row hk t r Z)
      · have hcont := continuousOn_independentPath hΦ hs hT hhle (Z k)
        refine hcont.congr ?_
        intro r hr
        simpa using (backgroundPath_succ_eq_of_not_mem (α := α) (n := n)
          (s := s) (Φ := Φ) χ row hk t r Z)

/-- Unconditional continuity in time of the tested iterates for every initial configuration. -/
lemma continuousOn_testedPath_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N) :
    ∀ t : ℕ, ContinuousOn
      (fun r : ℝ => testedPath α χ row Φ n s N i j start t r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hbg := continuousOn_backgroundPath_all (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z
  intro t
  induction t with
  | zero =>
      simpa [testedPath] using
        continuousOn_independentPath hΦ hs hT hhle (Z start)
  | succ t ih =>
      let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t r Z -
            backgroundPath α χ row Φ n s N i j n k r Z))
          (velocity (testedPath α χ row Φ n s N i j start t r Z -
            backgroundPath α χ row Φ n s N i j n k r Z))
      have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) (signH row N)) := by
        refine continuousOn_smul_const_fun ?_ ((N : ℝ)⁻¹)
        refine continuousOn_finsetSum _ (fun k _ => ?_)
        exact continuousOn_predictionQ_comp hχ
          (ih.sub (hbg n k))
      have hcont := continuousOn_integralUpdate rhs (Z start) hhpos.le hrhs
      refine hcont.congr ?_
      intro r hr
      exact (testedPath_succ_eq α χ row Φ n s N i j start t r Z)

/-- The `hScont` input of `final_one_particle_limit`. -/
lemma continuousOn_scaledPath_testedFamily
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N) :
    ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  intro t z
  have hcont := continuousOn_testedPath_all (Φ := Φ) hΦ hχ hrow hN hs hT n i j start Z t
  have hfun : (fun q : ℝ => scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q z) =
      fun q : ℝ => scalePhase (signBPrime row N) (signH row N)
        (testedPath α χ row Φ n s N i j start t q
          (Function.update Z start (unscalePhase (signBPrime row N) (signH row N) z))) := by
    funext q
    rfl
  rw [hfun]
  exact (continuous_scalePhase (signBPrime row N) (signH row N)).comp_continuousOn
    (continuousOn_testedPath_all (Φ := Φ) hΦ hχ hrow hN hs hT n i j start
      (Function.update Z start (unscalePhase (signBPrime row N) (signH row N) z)) t)

/-- The `hBcont` input of `final_one_particle_limit`, unconditionally. -/
lemma continuousOn_backgroundPath_final
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j : Fin N) (Z : Config N) :
    ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row Φ n s N i j n k q Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
  continuousOn_backgroundPath_all (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z n

/-- The order-one force input `hQ` at `lval = signB row N`, from S1/S4. -/
lemma exists_predictionScaledForceDerivInput_signB
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (PredictionScaledForceDerivInput α χ row N (signB row N) 1) :=
  predictionScaledForceDerivInput_one hα hχ row hd hdα hN
    (signB_pos' row hN) (signBPrime_le_signB_le_signH row hrow hN).2

end RieszChaos
