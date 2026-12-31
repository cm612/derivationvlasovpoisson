module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.AllR.S10Tail
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10AllRCore
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10AllRMeas

/-! Version for two laws of
`RieszChaos.ProofsB.S10.AllR.S10Tail`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma measurable_allRTailMean'_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (hbase : GPath α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) {N : ℕ} (flow : IndependentVlasovFlow α T f) (i j : Fin N)
    (n : ℕ) (hN : 1 ≤ N) :
    Measurable (fun Z : Config N => allRTailMean α χ row N flow s i j n Z) := by
  unfold allRTailMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  have hΔ : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ‖predictionDelta α f s N Z p‖) :=
    fun p => measurable_predictionDelta_norm_gen hbase hs N p
  have hpow := measurable_predictionBStarPow_Z
    (I := predictionIndexSet i j)
    (J := fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z)
    (v := fun Z p => ‖predictionDelta α f s N Z p‖)
    (fun k' p' => measurable_predictionJMatrix_Z (α := α) (T := T) (f := f)
      flow s (row := row) hN (signB_pos' row hN) k' p')
    hΔ (n - 1)
  refine measurable_predictionBStar_Z (I := predictionIndexSet i j) ?_ hpow k
  intro k' p'
  exact measurable_predictionJMatrix_Z (α := α) (T := T) (f := f)
    flow s (row := row) hN (signBPrime_pos' row hN) k' p'

lemma integrable_allRTailMean_of_delta_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
      (productLaw (lawN N) s N)) :
    Integrable (allRTailMean α χ row N flow s i j n) (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Dm : Config N → ℝ := allRTailDeltaMean (T := T) (f := f) α s N i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hmeas := measurable_allRTailMean'_gen χ hbase.toGPath hs row flow i j n hN
  have hcoeff0 : 0 ≤ (1 + 4 * 65 : ℝ) ^ n *
      (N : ℝ) ^ (allRBadExp row * (n : ℝ)) := by
    have := Real.rpow_nonneg hNpos.le (allRBadExp row * (n : ℝ))
    positivity
  have hdom : Integrable (fun Z => ((1 + 4 * 65 : ℝ) ^ n *
      (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * Dm Z) (productLaw (lawN N) s N) :=
    hΔ_int.const_mul _
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have hdet0 : ∀ k ∈ I,
      predictionRowSum (J0 Z) I k ≤
        65 * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signB_pos' row hN) (signB_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65_gen (Z := Z) hframe hrow hN hs
        (Or.inl rfl) k' p') I k
  have hdet1 : ∀ k ∈ I,
      predictionRowSum (J1 Z) I k ≤
        65 * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65_gen (Z := Z) hframe hrow hN hs
        (Or.inr rfl) k' p') I k
  have hbound := allRTailMean_le_bad χ row hrow hN hn
    (by norm_num : (0 : ℝ) ≤ 65) (by simpa [I, J0] using hdet0)
    (by simpa [I, J1] using hdet1)
  have hnn := allRTailMean_nonneg χ row flow s i j n Z hrow hN
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hbound

theorem int_tail_S10RowInputs_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
      (productLaw (lawN N) s N)) :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k))
      (productLaw (lawN N) s N) := by
  change Integrable (allRTailMean α χ row N flow s i j n) (productLaw (lawN N) s N)
  exact integrable_allRTailMean_of_delta_gen hbase hframe hrow hN hn hs hΔ_int

end RieszChaos.ProofsB.S10
