module

public import RieszChaos.ProofsB.S11.GoodComplement.Crude5
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma norm_deriv_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (start : Fin N) (t : ℕ) (Z : Config N) {u : ℝ}
    (hu0 : 0 < u) (huH : u < signH row N) :
    ‖deriv (fun r => testedPath α χ row Φ n s N i j start t r Z) u‖ ≤
      ‖velocity (Z start)‖ +
        max (profileFieldBound hbase)
          (qValBound α hα hχ row N) := by
  classical
  let CE : ℝ := profileFieldBound hbase
  let Qb : ℝ := qValBound α hα hχ row N
  let Cmax : ℝ := max CE Qb
  have hCE0 : 0 ≤ CE := profileFieldBound_nonneg hbase
  have hQb0 : 0 ≤ Qb := qValBound_nonneg α hα hχ row N
  have hCEle : CE ≤ Cmax := le_max_left _ _
  have hQble : Qb ≤ Cmax := le_max_right _ _
  have hu1 : u < 1 := lt_of_lt_of_le huH (le_of_lt (signH_lt_one_of_two_le row hrow hN2))
  have hu_le1 : u ≤ 1 := hu1.le
  cases t with
  | zero =>
    have hder0 := independentPath_hasDerivAt (α := α) (T := T) (f := f) (Φ := Φ)
      hΦ hs hbase.hT.le hu0 hu1 (Z start)
    have hder : HasDerivAt (fun r => testedPath α χ row Φ n s N i j start 0 r Z)
        (vlasovField α f (s + u) (independentPath Φ s u (Z start))) u := by
      simpa [testedPath] using hder0
    rw [hder.deriv]
    have hvel_ind := norm_velocity_independentPath_le (α := α) (T := T)
      hα hbase hΦ hs hu0.le hu_le1 (Z start)
    have hvel_le : ‖velocity (independentPath Φ s u (Z start))‖ ≤ ‖velocity (Z start)‖ + Cmax := by
      calc ‖velocity (independentPath Φ s u (Z start))‖
          ≤ ‖velocity (Z start)‖ + CE := hvel_ind
        _ ≤ ‖velocity (Z start)‖ + Cmax := by gcongr
    have hmem : s + u ∈ profileTimeInterval T := by
      unfold profileTimeInterval
      exact ⟨by linarith [hs.1, hu0.le], by linarith [hs.2, hu_le1]⟩
    have hfield : ‖rieszField α f (s + u)
        (position (independentPath Φ s u (Z start)))‖ ≤ CE :=
      norm_rieszField_le_profileFieldBound hbase hmem _
    have hfield_le : ‖rieszField α f (s + u)
        (position (independentPath Φ s u (Z start)))‖ ≤ ‖velocity (Z start)‖ + Cmax := by
      calc _ ≤ CE := hfield
        _ ≤ Cmax := hCEle
        _ ≤ ‖velocity (Z start)‖ + Cmax := by linarith [norm_nonneg (velocity (Z start))]
    rw [vlasovField, Prod.norm_def]
    exact max_le hvel_le hfield_le
  | succ t =>
    have hder := hasDerivAt_testedPath_succ (α := α) (T := T) (f := f)
      hχ hrow hbase hΦ hN hs n i j start t Z hu0 huH
    rw [hder.deriv]
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu0.le, huH.le⟩
    have hvel := norm_velocity_testedPath_le (α := α) (T := T) (f := f)
      hα hχ hrow hbase hΦ hN hs n i j start (t + 1) u huIcc Z
    have hQ := norm_testedRhs_le (α := α) (χ := χ) (row := row) (Φ := Φ)
      hα hχ hrow hN i j start t Z n s u huIcc
    have hvel' : ‖velocity (testedPath α χ row Φ n s N i j start (t + 1) u Z)‖ ≤
        ‖velocity (Z start)‖ + Cmax := by
      simpa [Cmax, CE, Qb] using hvel
    have hQ' : ‖testedRhs α χ row Φ n s N i j start t Z u‖ ≤
        ‖velocity (Z start)‖ + Cmax := by
      calc _ ≤ Qb := hQ
        _ ≤ Cmax := hQble
        _ ≤ ‖velocity (Z start)‖ + Cmax := by linarith [norm_nonneg (velocity (Z start))]
    rw [Prod.norm_def]
    exact max_le hvel' hQ'

lemma norm_phaseNewtonGenerator_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) (Z : Config N) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {Tconst : ℝ} (hT0 : 0 ≤ Tconst)
    (hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z' : Config N => testedPath α χ row Φ n s N i j start t r Z') Tconst) :
    ‖phaseNewtonGenerator α N Z
        (fun Z' => testedPath α χ row Φ n s N i j start t u Z')‖ ≤
      Tconst * ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
  classical
  have hterm : ∀ k : Fin N,
      ‖fderiv ℝ (fun z : Phase =>
          testedPath α χ row Φ n s N i j start t u (Function.update Z k z)) (Z k)
        (velocity (Z k), newtonAccel α N Z k)‖ ≤
      Tconst * (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
    intro k
    let fk : Phase → Phase := fun z =>
      testedPath α χ row Φ n s N i j start t u (Function.update Z k z)
    have hlip : LipschitzWith (Real.toNNReal Tconst) fk := by
      refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
      rw [Real.coe_toNNReal _ hT0, dist_eq_norm, dist_eq_norm]
      exact hcoord u hu Z k z z'
    have hfd : ‖fderiv ℝ fk (Z k)‖ ≤ Tconst := by
      have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := Z k) hlip
      simpa [Real.coe_toNNReal _ hT0] using h
    have hnormpair : ‖(velocity (Z k), newtonAccel α N Z k)‖ ≤
        ‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    calc ‖fderiv ℝ fk (Z k) (velocity (Z k), newtonAccel α N Z k)‖
        ≤ ‖fderiv ℝ fk (Z k)‖ * ‖(velocity (Z k), newtonAccel α N Z k)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Tconst * (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
          mul_le_mul hfd hnormpair (norm_nonneg _) hT0
  unfold phaseNewtonGenerator
  calc ‖∑ k : Fin N, fderiv ℝ (fun z : Phase =>
          testedPath α χ row Φ n s N i j start t u (Function.update Z k z)) (Z k)
        (velocity (Z k), newtonAccel α N Z k)‖
      ≤ ∑ k : Fin N, ‖fderiv ℝ (fun z : Phase =>
          testedPath α χ row Φ n s N i j start t u (Function.update Z k z)) (Z k)
        (velocity (Z k), newtonAccel α N Z k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin N, Tconst * (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = Tconst * ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
        rw [Finset.mul_sum]

end RieszChaos.ProofsB.S11
