module

public import RieszChaos.ProofsB.S11.GoodComplement.PhiCrude

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

noncomputable def crudeH {N : ℕ} (α : ℝ) (Z : Config N) : ℝ :=
  1 + ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)

lemma crudeH_nonneg {N : ℕ} (α : ℝ) (Z : Config N) : 0 ≤ crudeH α Z := by
  unfold crudeH
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => by positivity)

lemma sum_velocity_le_crudeH {N : ℕ} (α : ℝ) (Z : Config N) :
    ∑ k : Fin N, ‖velocity (Z k)‖ ≤ crudeH α Z := by
  unfold crudeH
  have h1 : ∑ k : Fin N, ‖velocity (Z k)‖ ≤
      ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact le_add_of_nonneg_right (norm_nonneg _)
  linarith

lemma sum_variation_le_crudeH {N : ℕ} (α : ℝ) (Z : Config N) :
    ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) ≤ crudeH α Z := by
  unfold crudeH; linarith

lemma norm_testedVariation_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (start : Fin N) (Z : Config N) {u : ℝ}
    (hu0 : 0 < u) (huH : u < signH row N)
    {Tconst : ℝ} (hT0 : 0 ≤ Tconst)
    (hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z' : Config N => testedPath α χ row Φ n s N i j start n r Z') Tconst) :
    ‖testedVariation α χ row Φ n s N i j start n u Z‖ ≤
      Tconst * (∑ k : Fin N,
          (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)) +
        (‖velocity (Z start)‖ +
          max (profileFieldBound hbase)
            (qValBound α hα hχ row N)) := by
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu0.le, huH.le⟩
  have hpN := norm_phaseNewtonGenerator_testedPath_le (α := α) (T := T) (f := f)
    (χ := χ) (row := row) hrow hbase hΦ hN hs n i j start n Z u huIcc hT0 hcoord
  have hd := norm_deriv_testedPath_le (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hbase hΦ hN hN2 hs n i j start n Z hu0 huH
  unfold testedVariation mathcalT
  calc ‖phaseNewtonGenerator α N Z
        (fun Z' => testedPath α χ row Φ n s N i j start n u Z') -
      deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) u‖
      ≤ ‖phaseNewtonGenerator α N Z
          (fun Z' => testedPath α χ row Φ n s N i j start n u Z')‖ +
        ‖deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) u‖ := norm_sub_le _ _
    _ ≤ Tconst * (∑ k : Fin N,
          (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)) +
        (‖velocity (Z start)‖ +
          max (profileFieldBound hbase)
            (qValBound α hα hχ row N)) :=
        add_le_add hpN hd

end RieszChaos.ProofsB.S11
