module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxC
public import RieszChaos.ProofsB.M6Uniform.M6RowSourceUniform
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S2S2StatementsProved
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.M6Uniform.M6RowSourceUniform`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

theorem m6_row_source_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
          Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
              (productLaw (lawN N) s N) ∧
            (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N)) ≤
              C * (N : ℝ) ^ η * signB row N ^ (1 + (row.d : ℝ)) := by
  intro η hη
  obtain ⟨CQ, hCQ0, hQev⟩ := s2_conditional_Q_close_proved_gen hbase hχ hrow hα hd2
  refine ⟨CQ, hCQ0, ?_⟩
  filter_upwards [hQev, eventually_ge_atTop (1 : ℕ)] with N hQN hNge
  intro s hs i j hij
  have hN : 1 ≤ N := by have := i.isLt; omega
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  haveI hμprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ hsprof
  have hμNprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]; infer_instance
  haveI := hμNprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set lval : ℝ := signB row N with hlvaldef
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ signH row N := signB_le_signH row hrow hN
  have hlS2 : IsS2Radius row N lval := by
    rw [hlvaldef, ← predictionRadii_zero row N]
    exact (isS2Radius_iff_exists_fin2 row N _).mpr ⟨0, rfl⟩
  have hQint := wbpQPair_pair_integrable_gen (T := T) (f := f)
    hbase hχ hrow hα hα2 hN hlpos hlh hsprof
  have hQmeas : Measurable (Function.uncurry (wbpQPair α χ row N lval)) :=
    measurable_wbpQPair_uncurry α hχ row N lval
  have hclose : ∀ ξ : Phase,
      ∫ z : Phase,
          ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
            rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure (lawN N) s) ≤
        CQ * lval ^ (1 + (row.d : ℝ)) := by
    intro ξ
    exact gaC_Q_close_lawN_pt hbase hχ hrow hα hN hlpos hlh hsprof ξ (hQN lval hlS2 s hsprof ξ)
  set I : Finset (Fin N) := predictionIndexSet i j with hIdef
  
  have hterm_int : ∀ k ∈ I,
      Integrable (fun Z : Config N => wbpQPair α χ row N lval (Z i) (Z k))
        (productLaw (lawN N) s N) := by
    intro k hk
    have hki : i ≠ k := Ne.symm (mem_predictionIndexSet.mp hk).1
    have h := integrable_pair_eval_of_integrable (N := N)
      (μ := vlasovMeasure (lawN N) s) (P := wbpQPair α χ row N lval)
      hQmeas hQint (a := i) (b := k) hki
    rwa [← productLaw_eq_pi_gen (lawN := lawN)] at h
  have hterm_le : ∀ k ∈ I,
      (∫ Z : Config N, wbpQPair α χ row N lval (Z i) (Z k)
          ∂(productLaw (lawN N) s N)) ≤
        CQ * lval ^ (1 + (row.d : ℝ)) := by
    intro k hk
    have hki : i ≠ k := Ne.symm (mem_predictionIndexSet.mp hk).1
    have hEq := integral_pair_eval_of_integrable (N := N)
      (μ := vlasovMeasure (lawN N) s) (P := wbpQPair α χ row N lval)
      hQmeas hQint (a := i) (b := k) hki
    rw [← productLaw_eq_pi_gen (lawN := lawN)] at hEq
    rw [hEq]
    exact wbpQPair_pair_integral_le_gen (T := T) (f := f)
      hbase hχ hrow hα hα2 hN hlpos hlh hsprof hclose
  have hsum_int : Integrable
      (fun Z : Config N => ∑ k ∈ I, wbpQPair α χ row N lval (Z i) (Z k))
      (productLaw (lawN N) s N) :=
    integrable_finset_sum' I fun k hk => hterm_int k hk
  have hsrc_eq : (fun Z : Config N => sourceRow α χ row N i j Z) =
      fun Z => (1 / (N : ℝ)) *
        ∑ k ∈ I, wbpQPair α χ row N lval (Z i) (Z k) := by
    funext Z
    simp only [sourceRow, hIdef, hlvaldef]
  have hsrc_int : Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
      (productLaw (lawN N) s N) := by
    rw [hsrc_eq]; exact hsum_int.const_mul _
  refine ⟨hsrc_int, ?_⟩
  rw [hsrc_eq, integral_const_mul, integral_finsetSum I (fun k hk => hterm_int k hk)]
  have hcard : (I.card : ℝ) ≤ (N : ℝ) := by
    have hc : I.card ≤ N := by
      have := Finset.card_le_univ I
      simpa using this
    exact_mod_cast hc
  have hBQ0 : 0 ≤ CQ * lval ^ (1 + (row.d : ℝ)) :=
    mul_nonneg hCQ0 (Real.rpow_nonneg hlpos.le _)
  have hsum_le : (∑ k ∈ I,
      (∫ Z : Config N, wbpQPair α χ row N lval (Z i) (Z k)
        ∂(productLaw (lawN N) s N))) ≤
      (N : ℝ) * (CQ * lval ^ (1 + (row.d : ℝ))) := by
    calc ∑ k ∈ I, (∫ Z : Config N,
            wbpQPair α χ row N lval (Z i) (Z k) ∂(productLaw (lawN N) s N))
        ≤ ∑ _k ∈ I, (CQ * lval ^ (1 + (row.d : ℝ))) :=
          Finset.sum_le_sum fun k hk => hterm_le k hk
      _ = (I.card : ℝ) * (CQ * lval ^ (1 + (row.d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (CQ * lval ^ (1 + (row.d : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard hBQ0
  have hNη1 : (1 : ℝ) ≤ (N : ℝ) ^ η :=
    Real.one_le_rpow (by exact_mod_cast hN) hη.le
  calc (1 / (N : ℝ)) * (∑ k ∈ I,
        ∫ Z : Config N, wbpQPair α χ row N lval (Z i) (Z k)
          ∂(productLaw (lawN N) s N))
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * (CQ * lval ^ (1 + (row.d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = CQ * lval ^ (1 + (row.d : ℝ)) := by
        field_simp [hNpos.ne']
    _ ≤ CQ * (N : ℝ) ^ η * lval ^ (1 + (row.d : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hNη1
          (mul_nonneg hCQ0 (Real.rpow_nonneg hlpos.le (1 + (row.d : ℝ))))
        nlinarith
    _ = CQ * (N : ℝ) ^ η * signB row N ^ (1 + (row.d : ℝ)) := by
        rw [hlvaldef]

end RieszChaos.ProofsB.S11M6
