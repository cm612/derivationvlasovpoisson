module

public import RieszChaos.ProofsB.S10.R1.R1Moment01
public import RieszChaos.ProofsB.S10.R1.R1Bound

@[expose] public section
/-!
# S10 `r = 1`: the `L^{4/3}` moment of the `r = 0` mean row

This module discharges the explicit input `R1MomentInput` of `R1Bound`: the
`L^{4/3}` `lintegral` bound of the `r = 0` mean row `rowMeanB1W`, with a
polynomial constant.  It uses `predictionJ_le_poly` (`J^l <= 130 N`), the
pointwise domination `|K - Q_b| <= C |K|`, the `L^{4/3}` row bound of the bare
kernel (`Kforce_rpow43_lintegral_le`) and the elementary inequality
`(sum a_i)^p <= (card)^{p-1} sum a_i^p`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB
/-- Discharge of the explicit input `R1MomentInput`: the `L^{4/3}`
`lintegral` of the `r = 0` mean row is bounded by a constant times
`N^4`, uniformly in `i j`, from the `L^{4/3}` row bound of the bare kernel
`Kforce_rpow43_lintegral_le` and `|K - Q_b| <= Cqk |K|`. -/
theorem R1MomentInput_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) :
    R1MomentInput α T f χ row flow s := by
  classical
  obtain ⟨Cqk, hCqk0, hQK⟩ := exists_Qdiff_le_Kforce hα hχ
  obtain ⟨Kr43, hKr430, hKr43⟩ := Kforce_rpow43_lintegral_le (f := f) hbase hα hαmax
  refine ⟨260 ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) * 4 * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43,
    4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1
  intro i j
  have hN : 1 ≤ N := hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let μ := productLaw f s N
  let I := predictionIndexSet i j
  let W : Fin N → Config N → ℝ := fun k Z =>
    predictionWNoJ α χ row N (signB row N) i j k Z
  have hprob1 : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hprob1' : IsProbabilityMeasure (oneParticleMeasure (f s)) := hprob1
  have hprobP : IsProbabilityMeasure μ := by
    dsimp [μ]
    unfold productLaw productMeasure
    infer_instance
  have hdist_ae : ∀ᵐ Z ∂μ, ∀ a b : Fin N, a ≠ b → Z a ≠ Z b :=
    ae_phase_pair_ne (f := f) (s := s) (N := N)
  have hWnn : ∀ k Z, 0 ≤ W k Z := fun k Z =>
    predictionWNoJ_nonneg χ row (lval := signB row N) i j k Z
  have hWmeas : ∀ k, Measurable (fun Z : Config N => W k Z) := fun k =>
    measurable_predictionWNoJ hχ row N (signB row N) i j k
  have hcardI : (I.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_univ I
    simpa using (Nat.cast_le.mpr this : (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
  have hQKp : ∀ z z' : Phase, Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z' :=
    hQK row hrow hN (signB_pos' row hN) (signB_le_signH row hrow hN)
  -- Step A: a.e. deterministic bound of the `r = 0` mean row by `sum_k W_k`
  have hrow_le : ∀ᵐ Z ∂μ, rowMeanB1W α χ row N flow.Φ s i j Z ≤
      260 * (N : ℝ) * ∑ k ∈ I, W k Z := by
    filter_upwards [hdist_ae] with Z hZ
    have hMle : ∀ k v, predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v ≤
        130 * (N : ℝ) := by
      intro k v
      rw [predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hZ k v]
      exact Jker_le_poly hframe hrow hN (Or.inr rfl) hs (Z k) (Z v)
    rw [rowMeanB1W_eq]
    have hterm : (∑ k ∈ I, ∑ v ∈ I, predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          (W k Z + W v Z)) ≤
        (130 * (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I, (W k Z + W v Z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      exact mul_le_mul_of_nonneg_right (hMle k v) (add_nonneg (hWnn k Z) (hWnn v Z))
    have hsym : (∑ k ∈ I, ∑ v ∈ I, (W k Z + W v Z)) =
        2 * (I.card : ℝ) * ∑ k ∈ I, W k Z := by
      rw [show (∑ k ∈ I, ∑ v ∈ I, (W k Z + W v Z)) =
          (∑ k ∈ I, ∑ v ∈ I, W k Z) + (∑ k ∈ I, ∑ v ∈ I, W v Z) by
            simp_rw [Finset.sum_add_distrib]]
      have h1 : (∑ k ∈ I, ∑ v ∈ I, W k Z) = (I.card : ℝ) * ∑ k ∈ I, W k Z := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      have h2 : (∑ k ∈ I, ∑ v ∈ I, W v Z) = (I.card : ℝ) * ∑ k ∈ I, W k Z := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      rw [h1, h2]; ring
    have hsum_nn : 0 ≤ ∑ k ∈ I, W k Z := Finset.sum_nonneg fun k _ => hWnn k Z
    calc (1 / (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I,
          predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v * (W k Z + W v Z)
        ≤ (1 / (N : ℝ)) * ((130 * (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I, (W k Z + W v Z)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = (1 / (N : ℝ)) * (130 * (N : ℝ)) * (2 * (I.card : ℝ) * ∑ k ∈ I, W k Z) := by
          rw [hsym]; ring
      _ ≤ (1 / (N : ℝ)) * (130 * (N : ℝ)) * (2 * (N : ℝ) * ∑ k ∈ I, W k Z) := by
          have hnn : 0 ≤ (1 / (N : ℝ)) * (130 * (N : ℝ)) := by positivity
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardI hsum_nn) hnn
          linarith
      _ = 260 * (N : ℝ) * ∑ k ∈ I, W k Z := by
          field_simp
          ring
  -- Step B: pointwise `L^{4/3}` bound of `W_k`
  have hW43 : ∀ k ∈ I, ∀ Z : Config N,
      (W k Z) ^ (4 / 3 : ℝ) ≤
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
          (Cqk ^ (4 / 3 : ℝ) *
              ((N : ℝ) ^ (1 / 3 : ℝ) *
                ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) +
            (Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ)) := by
    intro k hk Z
    have hW_eq : W k Z = (1 / (N : ℝ)) *
        ((∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) +
          Kforce α (Z k) (Z i)) :=
      predictionWNoJ_eq_Qdiff_Kforce α χ row N (signB row N) i j Z k
    have hx0 : 0 ≤ ∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p) :=
      Finset.sum_nonneg fun p _ => Qdiff_nonneg α χ row N (signB row N) _ _
    have hy0 : 0 ≤ Kforce α (Z k) (Z i) := Kforce_nonneg α _ _
    have hstep1 : (W k Z) ^ (4 / 3 : ℝ) =
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          ((∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) +
            Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ) := by
      rw [hW_eq, Real.mul_rpow (by positivity) (by linarith)]
    have hS43 := rpow43_add_le _ _ hx0 hy0
    have hQsum : (∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) ≤
        Cqk * ∑ p ∈ I.erase k, Kforce α (Z k) (Z p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hQKp (Z k) (Z p)
    have hKsum_nn : 0 ≤ ∑ p ∈ I.erase k, Kforce α (Z k) (Z p) :=
      Finset.sum_nonneg fun p _ => Kforce_nonneg α _ _
    have hcardK : ((I.erase k).card : ℝ) ≤ (N : ℝ) := by
      have h1 := Finset.card_le_univ (I.erase k)
      have h2 : ((I.erase k).card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
        exact_mod_cast h1
      simpa using h2
    have hQ43 : (∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) ^ (4 / 3 : ℝ) ≤
        Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) := by
      have ha := Real.rpow_le_rpow hx0 hQsum (by norm_num : (0:ℝ) ≤ 4 / 3)
      have hb : (Cqk * ∑ p ∈ I.erase k, Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) =
          Cqk ^ (4 / 3 : ℝ) * (∑ p ∈ I.erase k, Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) :=
        Real.mul_rpow hCqk0 hKsum_nn
      have hc := rpow43_finset_sum_le (I.erase k) (fun p => Kforce α (Z k) (Z p))
        (fun p _ => Kforce_nonneg α _ _)
      have hd : ((I.erase k).card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hcardK (by norm_num)
      have he : ((I.erase k).card : ℝ) ^ (1 / 3 : ℝ) *
          ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) ≤
          (N : ℝ) ^ (1 / 3 : ℝ) *
            ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)
      calc (∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) ^ (4 / 3 : ℝ)
          ≤ (Cqk * ∑ p ∈ I.erase k, Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) := ha
        _ = Cqk ^ (4 / 3 : ℝ) * (∑ p ∈ I.erase k, Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) := hb
        _ ≤ Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
              ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (hc.trans he) (Real.rpow_nonneg hCqk0 _)
    calc (W k Z) ^ (4 / 3 : ℝ)
        = (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) +
              Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ) := hstep1
      _ ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (2 ^ (1 / 3 : ℝ) *
            ((∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) ^ (4 / 3 : ℝ) +
              (Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hS43 (by positivity)
      _ ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
                ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) +
              (Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ))) := by
          gcongr
      _ = (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
                ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) +
              (Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ)) := by ring
  -- Step C: assemble the `lintegral` bound
  have hrow_nn : ∀ Z, 0 ≤ rowMeanB1W α χ row N flow.Φ s i j Z := fun Z =>
    rowMeanB1W_nonneg hrow hN i j Z
  have hpow_ae : ∀ᵐ Z ∂μ, (rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ) ≤
      (260 * (N : ℝ)) ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
        ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ)) := by
    filter_upwards [hrow_le] with Z hZ
    have h1 : (rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ) ≤
        (260 * (N : ℝ) * ∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (hrow_nn Z) hZ (by norm_num)
    have h2 : (260 * (N : ℝ) * ∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) =
        (260 * (N : ℝ)) ^ (4 / 3 : ℝ) * (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) :=
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun k _ => hWnn k Z)
    have h3 : (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) := by
      have hb := rpow43_finset_sum_le I (fun k => W k Z) (fun k _ => hWnn k Z)
      refine hb.trans ?_
      have hd : (I.card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hcardI (by norm_num)
      exact mul_le_mul_of_nonneg_right hd
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hWnn k Z) _)
    calc (rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ)
        ≤ (260 * (N : ℝ) * ∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) := h1
      _ = (260 * (N : ℝ)) ^ (4 / 3 : ℝ) * (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) := h2
      _ ≤ (260 * (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity) _)
  have hmeas_W43 : ∀ k : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ))) := by
    intro k
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (hWmeas k)).ennreal_ofReal
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ))) :=
    Finset.measurable_sum I fun k _ => hmeas_W43 k

  -- measurability of the bare-kernel `4/3` powers
  have hmeas_K43 : ∀ a b : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))) := by
    intro a b
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (measurable_config_Kforce_real α a b)).ennreal_ofReal
  -- the bare-kernel `L^{4/3}` pair bound with the SAME constant `Kr43`
  have hpair_le : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal Kr43 := by
    intro a b hab
    let F : Phase → Phase → ℝ≥0∞ := fun z c =>
      ENNReal.ofReal ((Kforce α z c) ^ (4 / 3 : ℝ))
    have hFmeas : Measurable (Function.uncurry F) := by
      have hpos : Measurable (fun p : Phase × Phase => position p.2 - position p.1) := by
        have h1 : Measurable (fun p : Phase × Phase => position p.1) :=
          measurable_fst.comp measurable_fst
        have h2 : Measurable (fun p : Phase × Phase => position p.2) :=
          measurable_fst.comp measurable_snd
        exact h2.sub h1
      have hnorm : Measurable (fun p : Phase × Phase =>
          ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.2 - position p.1)‖) :=
        (((RieszChaos.Proofs.pr_rieszKernel_measurable _).comp hpos).norm).ennreal_ofReal
      have hEq : Function.uncurry F =
          fun p : Phase × Phase =>
            ENNReal.ofReal ‖rieszKernel ((4 / 3 : ℝ) * α) (position p.2 - position p.1)‖ := by
        funext p
        simp only [Function.uncurry, F]
        rw [Kforce_rpow43_eq_kernel hα (p.1) (p.2)]
      rw [hEq]
      exact hnorm
    have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr43 := by
      intro c
      calc ∫⁻ z : Phase, F z c ∂(vlasovMeasure f s)
          = ∫⁻ z : Phase, ENNReal.ofReal ((Kforce α c z) ^ (4 / 3 : ℝ))
              ∂(vlasovMeasure f s) := by
            refine lintegral_congr fun z => ?_
            simp only [F]
            rw [Kforce_comm α z c]
        _ ≤ ENNReal.ofReal Kr43 := hKr43 s hsprof c
    have hmain := productLaw_left_le (f := f) (s := s) (N := N) hab F hFmeas hFA
    refine le_trans (le_of_eq ?_) hmain
    refine lintegral_congr fun Z => ?_
    simp only [F]
    rw [Kforce_comm α (Z b) (Z a)]
  -- per-`k` bound
  have hc0_nn : 0 ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) := by positivity
  have hk_bound : ∀ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
        (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43)) := by
    intro k hk
    have hkN : k ≠ i := (mem_predictionIndexSet.mp hk).1
    let A : Config N → ℝ := fun Z => Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
      ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))
    let S2 : Config N → ℝ := fun Z => (Kforce α (Z k) (Z i)) ^ (4 / 3 : ℝ)
    have hAnn : ∀ Z, 0 ≤ A Z := by
      intro Z
      have h1 : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
      have h2 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
      have h3 : 0 ≤ ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) :=
        Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _
      positivity
    have hS2nn : ∀ Z, 0 ≤ S2 Z := fun Z => Real.rpow_nonneg (Kforce_nonneg α _ _) _
    have hsum_meas_k : Measurable (fun Z : Config N =>
        ∑ p ∈ I.erase k, ENNReal.ofReal ((Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) :=
      Finset.measurable_sum (I.erase k) fun p _ => hmeas_K43 k p
    have hAeq : (fun Z : Config N => ENNReal.ofReal (A Z)) =
        fun Z => ENNReal.ofReal (Cqk ^ (4 / 3 : ℝ)) *
          (ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ p ∈ I.erase k, ENNReal.ofReal ((Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) := by
      funext Z
      simp only [A]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun p _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)]
    have hAmeas : Measurable (fun Z : Config N => ENNReal.ofReal (A Z)) := by
      rw [hAeq]
      exact measurable_const.mul (measurable_const.mul hsum_meas_k)
    have hS2meas : Measurable (fun Z : Config N => ENNReal.ofReal (S2 Z)) := hmeas_K43 k i
    have hmeas_sum_real : Measurable (fun Z : Config N =>
        ENNReal.ofReal (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) := by
      have hEq : (fun Z : Config N => ENNReal.ofReal
          (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) =
          fun Z => ∑ p ∈ I.erase k, ENNReal.ofReal ((Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) := by
        funext Z
        exact ENNReal.ofReal_sum_of_nonneg
          (fun p _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)
      rw [hEq]
      exact hsum_meas_k
    have hinner : ∫⁻ Z : Config N, ENNReal.ofReal
        (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal ((N : ℝ) * Kr43) := by
      have hsumint : ∫⁻ Z : Config N, ENNReal.ofReal
          (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) ∂μ =
          ∑ p ∈ I.erase k, ∫⁻ Z : Config N,
            ENNReal.ofReal ((Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) ∂μ := by
        have hEq : (fun Z : Config N => ENNReal.ofReal
            (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) =
            fun Z => ∑ p ∈ I.erase k, ENNReal.ofReal ((Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) := by
          funext Z
          exact ENNReal.ofReal_sum_of_nonneg
            (fun p _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)
        rw [hEq]
        exact lintegral_finsetSum (I.erase k) (fun p _ => hmeas_K43 k p)
      rw [hsumint]
      calc ∑ p ∈ I.erase k, ∫⁻ Z : Config N,
            ENNReal.ofReal ((Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) ∂μ
          ≤ ∑ _p ∈ I.erase k, ENNReal.ofReal Kr43 := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact hpair_le k p (Finset.mem_erase.mp hp).1.symm
        _ = ENNReal.ofReal (((I.erase k).card : ℝ) * Kr43) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((N : ℝ) * Kr43) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcardK : ((I.erase k).card : ℝ) ≤ (N : ℝ) := by
              have h1 := Finset.card_le_univ (I.erase k)
              have h2 : ((I.erase k).card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
                exact_mod_cast h1
              simpa using h2
            exact mul_le_mul_of_nonneg_right hcardK hKr430
    have hinner2 : ∫⁻ Z : Config N, ENNReal.ofReal
        ((N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) := by
      have hmeas1 : Measurable (fun Z : Config N =>
          ENNReal.ofReal (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) :=
        hmeas_sum_real
      exact lintegral_const_mul_ofReal_le (μ := μ) (Real.rpow_nonneg hNpos.le _) hmeas1 hinner
    have hAbound : ∫⁻ Z : Config N, ENNReal.ofReal (A Z) ∂μ ≤
        ENNReal.ofReal (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43))) := by
      have hmeas2 : Measurable (fun Z : Config N => ENNReal.ofReal
          ((N : ℝ) ^ (1 / 3 : ℝ) *
            ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) := by
        have hEq : (fun Z : Config N => ENNReal.ofReal
            ((N : ℝ) ^ (1 / 3 : ℝ) *
              ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ))) =
            fun Z => ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
              ENNReal.ofReal (∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) := by
          funext Z
          exact ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _)
        rw [hEq]
        exact measurable_const.mul hmeas_sum_real
      exact lintegral_const_mul_ofReal_le (μ := μ) (Real.rpow_nonneg hCqk0 _) hmeas2 hinner2
    have hS2bound : ∫⁻ Z : Config N, ENNReal.ofReal (S2 Z) ∂μ ≤ ENNReal.ofReal Kr43 :=
      hpair_le k i hkN
    have hSint : ∫⁻ Z : Config N, ENNReal.ofReal (A Z + S2 Z) ∂μ =
        ∫⁻ Z : Config N, ENNReal.ofReal (A Z) ∂μ +
          ∫⁻ Z : Config N, ENNReal.ofReal (S2 Z) ∂μ := by
      rw [show (fun Z : Config N => ENNReal.ofReal (A Z + S2 Z)) =
          fun Z => ENNReal.ofReal (A Z) + ENNReal.ofReal (S2 Z) by
        funext Z; exact ENNReal.ofReal_add (hAnn Z) (hS2nn Z)]
      exact lintegral_add_left hAmeas (fun Z => ENNReal.ofReal (S2 Z))
    have hSmeas : Measurable (fun Z : Config N => ENNReal.ofReal (A Z + S2 Z)) := by
      rw [show (fun Z : Config N => ENNReal.ofReal (A Z + S2 Z)) =
          fun Z => ENNReal.ofReal (A Z) + ENNReal.ofReal (S2 Z) by
        funext Z; exact ENNReal.ofReal_add (hAnn Z) (hS2nn Z)]
      exact hAmeas.add hS2meas
    have hSbound : ∫⁻ Z : Config N, ENNReal.ofReal (A Z + S2 Z) ∂μ ≤
        ENNReal.ofReal (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43) := by
      rw [hSint]
      refine (add_le_add hAbound hS2bound).trans (le_of_eq ?_)
      have hnn : 0 ≤ Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) := by
        have h3 : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
        have h4 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
        positivity
      exact (ENNReal.ofReal_add hnn hKr430).symm
    calc ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∫⁻ Z : Config N, ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (A Z + S2 Z)) ∂μ := by
          refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
          have := hW43 k hk Z
          simpa only [A, S2] using this
      _ ≤ ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43)) :=
          lintegral_const_mul_ofReal_le (μ := μ) hc0_nn hSmeas hSbound
  -- assemble over `k`
  have hstepC : ∫⁻ Z : Config N,
      ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
        ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ := by
    calc ∫⁻ Z : Config N,
          ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∫⁻ Z : Config N, ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ))) ∂μ :=
          lintegral_mono_ae (hpow_ae.mono fun Z hZ => ENNReal.ofReal_le_ofReal hZ)
      _ = ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
            ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ := by
          have hEq : (fun Z : Config N => ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ) *
              ((N : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ)))) =
              fun Z => ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
                (ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
                  ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ))) := by
            funext Z
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg (hWnn k Z) _)]
          rw [hEq]
          calc ∫⁻ Z : Config N, ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
                (ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
                  ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ))) ∂μ
              = ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
                  ∫⁻ Z : Config N, ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
                    ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ :=
                lintegral_const_mul _ (measurable_const.mul hsum_meas)
            _ = ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
                  (ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
                    ∫⁻ Z : Config N, ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ) := by
                rw [lintegral_const_mul _ hsum_meas]
            _ = ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
                  ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
                  ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ := by
                rw [lintegral_finsetSum I (fun k _ => hmeas_W43 k)]
                ring
  -- final arithmetic
  have hsum_le : ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal ((N : ℝ) * ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
        (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43))) := by
    calc ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∑ _k ∈ I, ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43)) :=
          Finset.sum_le_sum fun k hk => hk_bound k hk
      _ = ENNReal.ofReal ((I.card : ℝ) * ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((N : ℝ) * ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcoef : 0 ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
              (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43) := by
            have h1 : 0 ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
            have h2 : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
            have h3 : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
            have h4 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
            positivity
          exact mul_le_mul_of_nonneg_right hcardI hcoef
  have hfinal : ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
        ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (260 ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) * 4 *
        (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * (N : ℝ) ^ (4 : ℝ)) := by
    have h1 : ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
        ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
        ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
          ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal ((N : ℝ) * ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr43)) + Kr43))) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    refine h1.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmar := r1_moment_arith (N := (N : ℝ)) (Cqk := Cqk) (Kr43 := Kr43) hNge1 hCqk0 hKr430
    simpa only [mul_assoc] using hmar
  calc ∫⁻ Z : Config N,
        ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ)) ∂μ
      ≤ ENNReal.ofReal ((260 * (N : ℝ)) ^ (4 / 3 : ℝ)) *
          ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ)) *
          ∑ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ := hstepC
    _ ≤ ENNReal.ofReal (260 ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) * 4 *
          (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * (N : ℝ) ^ (4 : ℝ)) := hfinal


end RieszChaos.ProofsB.S10.R1
