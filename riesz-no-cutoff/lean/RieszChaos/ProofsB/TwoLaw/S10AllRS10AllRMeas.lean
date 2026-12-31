module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas
public import RieszChaos.ProofsB.TwoLaw.ProofsCentring
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10AllRCore

/-! Version for two laws of
`RieszChaos.ProofsB.S10.AllR.S10AllRMeas`:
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

lemma integrable_allRPowMean_of_Wb_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {r n : ℕ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2)
    (hWb_int : Integrable (allRWbMean α χ row N flow s i j) (productLaw (lawN N) s N)) :
    Integrable (allRPowMean α χ row N flow s i j r) (productLaw (lawN N) s N) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hmeas := measurable_allRPowMean χ hχ row flow s i j r hN
  have hcoeff0 : 0 ≤ (1 + 4 * 65 : ℝ) ^ (n - 1) *
      (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have := Real.rpow_nonneg hNpos.le (allRBadExp row * ((n - 1 : ℕ) : ℝ))
    positivity
  have hdom : Integrable (fun Z => ((1 + 4 * 65 : ℝ) ^ (n - 1) *
      (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ))) *
        allRWbMean α χ row N flow s i j Z) (productLaw (lawN N) s N) :=
    hWb_int.const_mul _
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
  have hbound := allRPowMean_le_bad (r := r) (n := n) χ row hrow hN hn hr2 hrn
    (by norm_num : (0 : ℝ) ≤ 65) (by simpa [I, J0] using hdet0)
    (by simpa [I, J1] using hdet1)
  have hnn := allRPowMean_nonneg χ row flow s i j r Z hrow hN
  have hWnn := allRWbMean_nonneg χ row flow s i j Z
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hbound

theorem int_all_r_mean_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {p : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hp1 : 1 < p)
    (hWb_memLp : MemLp (allRWbMean α χ row N flow s i j)
        (ENNReal.ofReal p) (productLaw (lawN N) s N))
    (hμ : IsProbabilityMeasure (productLaw (lawN N) s N)) :
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      Integrable (allRPowMean α χ row N flow s i j r) (productLaw (lawN N) s N) := by
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    have h := ENNReal.ofReal_le_ofReal hp1.le
    simpa using h
  have hWb_int : Integrable (allRWbMean α χ row N flow s i j) (productLaw (lawN N) s N) :=
    hWb_memLp.integrable hp_ge
  intro r hr2 hrn
  exact integrable_allRPowMean_of_Wb_gen (lawN := lawN) hframe hχ hrow hN hn hs hr2 hrn hWb_int

lemma measurable_predictionDelta_norm_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (k : Fin N) :
    Measurable (fun Z : Config N => ‖predictionDelta α f s N Z k‖) := by
  have hTpos : 0 < T := hbase.hT
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hpos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hfield : Measurable (fun Z : Config N => rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable_gen hbase hsprof).comp hpos
  have hdelta : Measurable (fun Z : Config N => predictionDelta α f s N Z k) := by
    unfold predictionDelta
    exact (measurable_newtonAccel N k).sub hfield
  exact hdelta.norm

theorem int_pow_S10RowInputs_ge_two_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {p : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hp1 : 1 < p)
    (hWb_memLp : MemLp (allRWbMean α χ row N flow s i j)
        (ENNReal.ofReal p) (productLaw (lawN N) s N))
    (hμ : IsProbabilityMeasure (productLaw (lawN N) s N)) :
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
        (productLaw (lawN N) s N) := by
  intro r hr2 hrn
  change Integrable (allRPowMean α χ row N flow s i j r) (productLaw (lawN N) s N)
  exact int_all_r_mean_gen (lawN := lawN) hframe hχ hrow hN hn hs hp1 hWb_memLp hμ r hr2 hrn
