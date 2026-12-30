module

public import RieszChaos.ProofsB.S10.OneRow.M1MomentBounds

/-!
# Integrability, `L^{4/3}` moment and `L^1` mean bound of `allRTailDeltaMean`

The discrepancy row is `Δ_k = 𝔞_k - E_s(x_k)` with
`‖Δ_k‖ ≤ N^{-1} ∑_{j ≠ k} Kforce(Z k, Z j) + C_field`.  The `L^{4/3}`
moment is bounded by the bare-kernel `L^{4/3}` pair bound
(`Kforce_rpow43_pair_le`) and the `L^1` mean by the uniform `L^1` kernel
row bound (`indd_mu_kernel_bound`), both uniformly in `N` and `i ≠ j`.  In
particular `KΔ = 0` is admissible.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

/-- Measurability of the discrepancy mean row. -/
lemma measurable_allRTailDeltaMean
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) (i j : Fin N) :
    Measurable (fun Z : Config N =>
      allRTailDeltaMean (T := T) (f := f) α s N i j Z) := by
  unfold allRTailDeltaMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  exact measurable_predictionDelta_norm hbase hs N k

/-- Deterministic pointwise bound of a single discrepancy `‖Δ_k‖`. -/
lemma predictionDelta_norm_le
    {α : ℝ} {f : ℝ → Phase → ℝ}
    {s : ℝ} {N : ℕ} (hN : 1 ≤ N) (Z : Config N) (k : Fin N) {Cfield : ℝ}
    (hfield : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Cfield) :
    ‖predictionDelta α f s N Z k‖ ≤
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) + Cfield := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  unfold predictionDelta
  refine le_trans (norm_sub_le _ _) ?_
  have hna : ‖newtonAccel α N Z k‖ ≤
      (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) := by
    unfold newtonAccel
    rw [norm_smul]
    have hcoef : ‖(1 / (N : ℝ) : ℝ)‖ = (1 / (N : ℝ)) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hcoef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ j ∈ Finset.univ.erase k,
          rieszKernel α (position (Z k) - position (Z j))‖
        ≤ ∑ j ∈ Finset.univ.erase k,
            ‖rieszKernel α (position (Z k) - position (Z j))‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) := rfl
  have hfld : ‖rieszField α f s (position (Z k))‖ ≤ Cfield :=
    hfield (position (Z k))
  linarith

/-- `L^{4/3}` lintegral bound of a single `‖Δ_k‖`, with the `Kforce`
`L^{4/3}` pair constant `Kr` and the uniform field bound `Cfield`. -/
lemma predictionDelta_rpow43_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (k : Fin N) {Kr Cfield : ℝ}
    (hKr0 : 0 ≤ Kr) (hCfield0 : 0 ≤ Cfield)
    (hfield : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Cfield)
    (hpair : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
          ∂(productLaw f s N) ≤ ENNReal.ofReal Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))
        ∂(productLaw f s N) ≤
      ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) := by
  classical
  let μ := productLaw f s N
  haveI hprob : IsProbabilityMeasure μ := by
    haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
    exact isProbabilityMeasure_productLaw (f := f) (t := s) (N := N) inferInstance
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  let S : Config N → ℝ := fun Z =>
    (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)
  have hSnn : ∀ Z : Config N, 0 ≤ S Z := by
    intro Z
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun j _ => Kforce_nonneg α _ _
  have hmeas_K43 : ∀ a b : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))) := by
    intro a b
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (measurable_config_Kforce_real α a b)).ennreal_ofReal
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase k, ENNReal.ofReal ((Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ))) :=
    Finset.measurable_sum _ fun j _ => hmeas_K43 k j
  have hmeas_S43 : Measurable (fun Z : Config N =>
      ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ))) := by
    have hSmeas : Measurable S := by
      unfold S
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
      exact measurable_config_Kforce_real α k j
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp hSmeas).ennreal_ofReal
  have hS43 : ∀ Z : Config N,
      (S Z) ^ (4 / 3 : ℝ) ≤
        (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) := by
    intro Z
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j) :=
      Finset.sum_nonneg fun j _ => Kforce_nonneg α _ _
    have hstep : ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ^
          (4 / 3 : ℝ) =
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          (∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) :=
      Real.mul_rpow (by positivity) hsum_nn
    change ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ^
        (4 / 3 : ℝ) ≤ _
    rw [hstep]
    have hc := rpow43_finset_sum_le (Finset.univ.erase k)
      (fun j => Kforce α (Z k) (Z j)) (fun j _ => Kforce_nonneg α _ _)
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (N : ℝ) := by
      have h1 := Finset.card_le_univ (Finset.univ.erase k)
      have h2 : ((Finset.univ.erase k).card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ) := by
        exact_mod_cast h1
      simpa using h2
    have hd : ((Finset.univ.erase k).card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcard (by norm_num)
    have hsum43_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _
    have hbound : (∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) :=
      le_trans hc (mul_le_mul_of_nonneg_right hd hsum43_nn)
    have hpow : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ)⁻¹ := by
      rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le (4 / 3 : ℝ),
        ← Real.rpow_add hNpos]
      norm_num
      exact Real.rpow_neg_one _
    calc (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            (∑ j ∈ Finset.univ.erase k, Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)
        ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) *
              ∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) := by ring
      _ = (1 / (N : ℝ)) *
            ∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ) := by
          rw [hpow, one_div]
  have hpair_sum_eq :
      ∫⁻ Z : Config N, ENNReal.ofReal
        (∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ))
        ∂μ = ∑ j ∈ Finset.univ.erase k, ∫⁻ Z : Config N,
          ENNReal.ofReal ((Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) ∂μ := by
    have hEq : (fun Z : Config N => ENNReal.ofReal
        (∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ))) =
        fun Z => ∑ j ∈ Finset.univ.erase k,
          ENNReal.ofReal ((Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) := by
      funext Z
      exact ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)
    rw [hEq]
    exact lintegral_finsetSum _ (fun j _ => hmeas_K43 k j)
  have hpair_sum_le :
      ∫⁻ Z : Config N, ENNReal.ofReal
        (∑ j ∈ Finset.univ.erase k, (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ))
        ∂μ ≤ ENNReal.ofReal ((N : ℝ) * Kr) := by
    rw [hpair_sum_eq]
    calc ∑ j ∈ Finset.univ.erase k, ∫⁻ Z : Config N,
          ENNReal.ofReal ((Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∑ _j ∈ Finset.univ.erase k, ENNReal.ofReal Kr := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact hpair k j (Finset.mem_erase.mp hj).1.symm
      _ = ENNReal.ofReal (((Finset.univ.erase k).card : ℝ) * Kr) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((N : ℝ) * Kr) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (N : ℝ) := by
            have h1 := Finset.card_le_univ (Finset.univ.erase k)
            have h2 : ((Finset.univ.erase k).card : ℝ) ≤
                ((Finset.univ : Finset (Fin N)).card : ℝ) := by
              exact_mod_cast h1
            simpa using h2
          exact mul_le_mul_of_nonneg_right hcard hKr0
  have hS_int_le :
      ∫⁻ Z : Config N, ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal Kr := by
    have hEq : (fun Z : Config N => ENNReal.ofReal
          ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
            (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ))) =
        fun Z => ENNReal.ofReal ((1 / (N : ℝ))) *
          ∑ j ∈ Finset.univ.erase k,
            ENNReal.ofReal ((Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) := by
      funext Z
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)
    calc ∫⁻ Z : Config N, ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ)) ∂μ
        ≤ ∫⁻ Z : Config N, ENNReal.ofReal
            ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase k,
              (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) ∂μ := by
          refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
          exact hS43 Z
      _ = ENNReal.ofReal ((1 / (N : ℝ))) *
            ∫⁻ Z : Config N, ∑ j ∈ Finset.univ.erase k,
              ENNReal.ofReal ((Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) ∂μ := by
          rw [hEq]
          exact lintegral_const_mul _ hsum_meas
      _ = ENNReal.ofReal ((1 / (N : ℝ))) *
            ∫⁻ Z : Config N, ENNReal.ofReal
              (∑ j ∈ Finset.univ.erase k,
                (Kforce α (Z k) (Z j)) ^ (4 / 3 : ℝ)) ∂μ := by
          congr 1
          exact lintegral_congr fun Z =>
            (ENNReal.ofReal_sum_of_nonneg
              (fun j _ => Real.rpow_nonneg (Kforce_nonneg α _ _) _)).symm
      _ ≤ ENNReal.ofReal ((1 / (N : ℝ))) * ENNReal.ofReal ((N : ℝ) * Kr) :=
          mul_le_mul_of_nonneg_left hpair_sum_le zero_le
      _ = ENNReal.ofReal Kr := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have hDelta_le : ∀ Z : Config N,
      (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) ≤
        2 ^ (1 / 3 : ℝ) * ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ)) := by
    intro Z
    have hle := predictionDelta_norm_le (α := α) (f := f) (s := s) hN Z k hfield
    have h1 : (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) ≤
        (S Z + Cfield) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
    exact le_trans h1 (rpow43_add_le _ _ (hSnn Z) hCfield0)
  calc ∫⁻ Z : Config N,
        ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ
      ≤ ∫⁻ Z : Config N, ENNReal.ofReal (2 ^ (1 / 3 : ℝ) *
          ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ))) ∂μ := by
        refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hDelta_le Z)
    _ = ENNReal.ofReal (2 ^ (1 / 3 : ℝ)) *
          ∫⁻ Z : Config N, ENNReal.ofReal
            ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ)) ∂μ := by
        have hEq : (fun Z : Config N => ENNReal.ofReal (2 ^ (1 / 3 : ℝ) *
              ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ)))) =
            fun Z => ENNReal.ofReal (2 ^ (1 / 3 : ℝ)) *
              ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ)) := by
          funext Z
          exact ENNReal.ofReal_mul (by positivity)
        rw [hEq]
        refine lintegral_const_mul _ ?_
        have hEq2 : (fun Z : Config N => ENNReal.ofReal
              ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ))) =
            fun Z => ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ)) +
              ENNReal.ofReal (Cfield ^ (4 / 3 : ℝ)) := by
          funext Z
          exact ENNReal.ofReal_add (Real.rpow_nonneg (hSnn Z) _)
            (Real.rpow_nonneg hCfield0 _)
        rw [hEq2]
        exact hmeas_S43.add measurable_const
    _ = ENNReal.ofReal (2 ^ (1 / 3 : ℝ)) *
          (∫⁻ Z : Config N, ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ)) ∂μ +
            ∫⁻ Z : Config N, ENNReal.ofReal (Cfield ^ (4 / 3 : ℝ)) ∂μ) := by
        congr 1
        have hEq : (fun Z : Config N => ENNReal.ofReal
              ((S Z) ^ (4 / 3 : ℝ) + Cfield ^ (4 / 3 : ℝ))) =
            fun Z => ENNReal.ofReal ((S Z) ^ (4 / 3 : ℝ)) +
              ENNReal.ofReal (Cfield ^ (4 / 3 : ℝ)) := by
          funext Z
          exact ENNReal.ofReal_add (Real.rpow_nonneg (hSnn Z) _)
            (Real.rpow_nonneg hCfield0 _)
        rw [hEq]
        exact lintegral_add_left hmeas_S43 _
    _ ≤ ENNReal.ofReal (2 ^ (1 / 3 : ℝ)) *
          (ENNReal.ofReal Kr + ENNReal.ofReal (Cfield ^ (4 / 3 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine add_le_add hS_int_le (le_of_eq ?_)
        simp [lintegral_const]
    _ = ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) := by
        rw [← ENNReal.ofReal_add hKr0 (Real.rpow_nonneg hCfield0 _),
          ← ENNReal.ofReal_mul (by positivity)]

end RieszChaos.ProofsB.S10.M1
