module

public import RieszChaos.ProofsB.S10.OneRow.M1MomentBounds

/-!
# Uniform-in-time `L^{4/3}` moment of the one-row source mean

The fixed-time proof of `allRWbMean_rpow43_lintegral_le` uses only the
profile/frame constants and the uniform bare-kernel bound.  This module
records the ordered quantifiers
`∃ Cw, 0 ≤ Cw ∧ ∀ᶠ N, ∀ s ∈ [0,T], ...` and the resulting `MemLp` and
Bochner moment.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

/-- `L^{4/3}` lintegral bound of `allRWbMean`, uniform in `s ∈ [0,T]`,
`N` and `i, j`. -/
lemma allRWbMean_rpow43_lintegral_le_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        ∫⁻ Z : Config N,
            ENNReal.ofReal ((allRWbMean α χ row N flow s i j Z) ^ (4 / 3 : ℝ))
            ∂(productLaw f s N) ≤ ENNReal.ofReal Cw := by
  classical
  obtain ⟨Cqk, hCqk0, hQK⟩ := exists_Qdiff_le_Kforce hα hχ
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_rpow43_pair_le hbase hα hα2
  refine ⟨2 ^ (1 / 3 : ℝ) * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs i j
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let μ := productLaw f s N
  let I := predictionIndexSet i j
  let W : Fin N → Config N → ℝ := fun k Z =>
    predictionWNoJ α χ row N (signB row N) i j k Z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hprob : IsProbabilityMeasure μ := by
    haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
    exact isProbabilityMeasure_productLaw (f := f) (t := s) (N := N) inferInstance
  have hWnn : ∀ k Z, 0 ≤ W k Z := fun k Z =>
    predictionWNoJ_nonneg χ row (lval := signB row N) i j k Z
  have hWmeas : ∀ k, Measurable (fun Z : Config N => W k Z) := fun k =>
    measurable_predictionWNoJ hχ row N (signB row N) i j k
  have hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z' :=
    hQK row hrow hN (signB_pos' row hN) (signB_le_signH row hrow hN)
  -- pointwise `L^{4/3}` bound of `W_k`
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
      have ha := Real.rpow_le_rpow hx0 hQsum (by norm_num : (0 : ℝ) ≤ 4 / 3)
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
        mul_le_mul_of_nonneg_right hd
          (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)
      calc (∑ p ∈ I.erase k, Qdiff α χ row N (signB row N) (Z k) (Z p)) ^ (4 / 3 : ℝ)
          ≤ (Cqk * ∑ p ∈ I.erase k, Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) := ha
        _ = Cqk ^ (4 / 3 : ℝ) * (∑ p ∈ I.erase k, Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ) := hb
        _ ≤ Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) *
              ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hc.trans he) (Real.rpow_nonneg hCqk0 _)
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
  -- measurability of the bare-kernel `4/3` powers
  have hmeas_K43 : ∀ a b : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))) := by
    intro a b
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (measurable_config_Kforce_real α a b)).ennreal_ofReal
  have hpair_le : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal Kr := by
    intro a b hab
    exact hKr s hsprof N a b hab
  have hmeas_W43 : ∀ k : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ))) := by
    intro k
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (hWmeas k)).ennreal_ofReal
  -- per-`k` bound
  have hc0_nn : 0 ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) := by positivity
  have hk_bound : ∀ k ∈ I, ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
        (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr)) := by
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
        ENNReal.ofReal ((N : ℝ) * Kr) := by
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
          ≤ ∑ _p ∈ I.erase k, ENNReal.ofReal Kr := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact hpair_le k p (Finset.mem_erase.mp hp).1.symm
        _ = ENNReal.ofReal (((I.erase k).card : ℝ) * Kr) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((N : ℝ) * Kr) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcardK : ((I.erase k).card : ℝ) ≤ (N : ℝ) := by
              have h1 := Finset.card_le_univ (I.erase k)
              have h2 : ((I.erase k).card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
                exact_mod_cast h1
              simpa using h2
            exact mul_le_mul_of_nonneg_right hcardK hKr0
    have hinner2 : ∫⁻ Z : Config N, ENNReal.ofReal
        ((N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ p ∈ I.erase k, (Kforce α (Z k) (Z p)) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) := by
      exact lintegral_const_mul_ofReal_le (μ := μ) (Real.rpow_nonneg hNpos.le _)
        hmeas_sum_real hinner
    have hAbound : ∫⁻ Z : Config N, ENNReal.ofReal (A Z) ∂μ ≤
        ENNReal.ofReal (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr))) := by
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
    have hS2bound : ∫⁻ Z : Config N, ENNReal.ofReal (S2 Z) ∂μ ≤ ENNReal.ofReal Kr :=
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
        ENNReal.ofReal (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr) := by
      rw [hSint]
      refine (add_le_add hAbound hS2bound).trans (le_of_eq ?_)
      have hnn : 0 ≤ Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) := by
        have h3 : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
        have h4 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
        positivity
      exact (ENNReal.ofReal_add hnn hKr0).symm
    calc ∫⁻ Z : Config N, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∫⁻ Z : Config N, ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (A Z + S2 Z)) ∂μ := by
          refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
          have := hW43 k hk Z
          simpa only [A, S2] using this
      _ ≤ ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr)) :=
          lintegral_const_mul_ofReal_le (μ := μ) hc0_nn hSmeas hSbound
  -- convexity of `x ↦ x^{4/3}` for the mean row
  have hcardI : (I.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_univ I
    simpa using (Nat.cast_le.mpr this : (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
  have hpow : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ)⁻¹ := by
    rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le (4 / 3 : ℝ),
      ← Real.rpow_add hNpos]
    norm_num
    exact Real.rpow_neg_one _
  have hmean_pow : ∀ Z : Config N,
      (allRWbMean α χ row N flow s i j Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ)⁻¹ * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) := by
    intro Z
    have hSnn : 0 ≤ ∑ k ∈ I, W k Z := Finset.sum_nonneg fun k _ => hWnn k Z
    have h1 : (allRWbMean α χ row N flow s i j Z) ^ (4 / 3 : ℝ) =
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) := by
      unfold allRWbMean predictionRowMean
      rw [Real.mul_rpow (by positivity) hSnn]
    rw [h1]
    have h2 : (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) ≤
        (I.card : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) :=
      rpow43_finset_sum_le I (fun k => W k Z) (fun k _ => hWnn k Z)
    have h3 : (I.card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcardI (by norm_num)
    have hsum_nn : 0 ≤ ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hWnn k Z) _
    have h4 : (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) :=
      le_trans h2 (mul_le_mul_of_nonneg_right h3 hsum_nn)
    calc (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (∑ k ∈ I, W k Z) ^ (4 / 3 : ℝ)
        ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) := by ring
      _ = (N : ℝ)⁻¹ * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ) := by rw [hpow]
  -- assemble the lintegral bound
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ))) :=
    Finset.measurable_sum I fun k _ => hmeas_W43 k
  have hcard_inv : (N : ℝ)⁻¹ * (I.card : ℝ) ≤ 1 := by
    have : (I.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hcardI
    simpa [div_eq_mul_inv, mul_comm] using this
  have hCw0 : 0 ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
      (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr) := by
    have h1 : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
    have h2 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
    positivity
  calc ∫⁻ Z : Config N,
        ENNReal.ofReal ((allRWbMean α χ row N flow s i j Z) ^ (4 / 3 : ℝ)) ∂μ
      ≤ ∫⁻ Z : Config N,
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ)) ∂μ := by
        refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
        exact hmean_pow Z
    _ = ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ Z : Config N, ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ := by
        have hEq : (fun Z : Config N =>
            ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ k ∈ I, (W k Z) ^ (4 / 3 : ℝ))) =
            fun Z => ENNReal.ofReal (N : ℝ)⁻¹ *
              ∑ k ∈ I, ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) := by
          funext Z
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg (hWnn k Z) _)]
        rw [hEq]
        exact lintegral_const_mul _ hsum_meas
    _ = ENNReal.ofReal (N : ℝ)⁻¹ *
          ∑ k ∈ I, ∫⁻ Z : Config N,
            ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ := by
        rw [lintegral_finsetSum I (fun k _ => hmeas_W43 k)]
    _ ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal
          ((I.card : ℝ) * ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc ∑ k ∈ I, ∫⁻ Z : Config N,
              ENNReal.ofReal ((W k Z) ^ (4 / 3 : ℝ)) ∂μ
            ≤ ∑ _k ∈ I, ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
                (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr)) :=
              Finset.sum_le_sum fun k hk => hk_bound k hk
          _ = ENNReal.ofReal ((I.card : ℝ) *
                ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
                  (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((N : ℝ)⁻¹ * ((I.card : ℝ) *
          ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
            (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
          (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (N : ℝ)⁻¹ * (I.card : ℝ) ≤ 1 := hcard_inv
        nlinarith [hCw0, this]
    _ ≤ ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr) := by
        refine ENNReal.ofReal_le_ofReal ?_
        -- `(1/N)^{4/3} * N^{1/3} * N = 1` and `(1/N)^{4/3} ≤ 1`
        have h1 : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = 1 := by
          rw [hpow, inv_mul_cancel₀ hNpos.ne']
        have h2 : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) ≤ 1 := by
          rw [one_div, Real.inv_rpow hNpos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hNge1 (by norm_num))
        have h3 : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
        have h4 : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
        have h5 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
        have hKrnn : 0 ≤ Kr := hKr0
        calc (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) *
              (Cqk ^ (4 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)) + Kr)
            = (2 : ℝ) ^ (1 / 3 : ℝ) * Kr *
                (Cqk ^ (4 / 3 : ℝ) *
                  ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ)) +
                (1 / (N : ℝ)) ^ (4 / 3 : ℝ)) := by ring
          _ = (2 : ℝ) ^ (1 / 3 : ℝ) * Kr * (Cqk ^ (4 / 3 : ℝ) * 1 +
                (1 / (N : ℝ)) ^ (4 / 3 : ℝ)) := by rw [h1]
          _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * Kr * (Cqk ^ (4 / 3 : ℝ) * 1 + 1) := by
              gcongr
          _ = 2 ^ (1 / 3 : ℝ) * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr := by ring

/-- `MemLp` and the Bochner `L^{4/3}` moment of `allRWbMean`, uniform in
`s ∈ [0,T]`, large `N` and `i, j`, with a single constant. -/
theorem allRWbMean_moment_rpow43_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        MemLp (allRWbMean α χ row N flow s i j)
            (ENNReal.ofReal (4 / 3 : ℝ)) (productLaw f s N) ∧
        (∫ Z, (allRWbMean α χ row N flow s i j Z) ^ (4 / 3 : ℝ)
            ∂(productLaw f s N)) ≤ Cw := by
  obtain ⟨Cw, hCw0, hCw⟩ :=
    allRWbMean_rpow43_lintegral_le_uniform (T := T) hbase hframe hχ hrow hα hα2
  refine ⟨Cw, hCw0, ?_⟩
  filter_upwards [hCw, eventually_ge_atTop (1 : ℕ)] with N hCwN _hN
  intro s hs i j
  have hmeas : Measurable (fun Z : Config N => allRWbMean α χ row N flow s i j Z) :=
    measurable_allRWbMean χ hχ row flow s i j
  have hnn : ∀ Z, 0 ≤ allRWbMean α χ row N flow s i j Z := fun Z =>
    allRWbMean_nonneg χ row flow s i j Z
  exact ⟨memLp_of_lintegral_rpow_le (by norm_num : (0 : ℝ) < 4 / 3) hmeas hnn
      (hCwN s hs i j),
    integral_rpow_le_of_lintegral (by norm_num : (0 : ℝ) < 4 / 3) hmeas hnn hCw0
      (hCwN s hs i j)⟩

end RieszChaos.ProofsB.S10.M1
