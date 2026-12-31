module

public import RieszChaos.ProofsB.CutBIII.MomentVelocity
public import RieszChaos.ProofsB.S11.GoodComplement.MomentsCore

/-!
# `L^{4/3}` moment of the crude majorant under a weighted-decay law

General-D replacement for `exists_productLaw_crudeH_rpow43_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-- General-D replacement for `exists_productLaw_crudeH_rpow43_le`:
under a weighted-decay law family `F`, `crudeH α` has a uniform
`L^{4/3}` moment `M * N^2` and is integrable. -/
theorem cut_crudeH_rpow43_le_of_decay
    {α T : ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hF : CutLawDecay T F) (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ M P : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ N : ℕ, 1 ≤ N →
      (∫⁻ Z : Config N,
          ENNReal.ofReal ((crudeH α Z) ^ (4 / 3 : ℝ))
          ∂(productLaw (F N) s N) ≤
        ENNReal.ofReal (M * (N : ℝ) ^ P)) ∧
      Integrable (fun Z : Config N => crudeH α Z) (productLaw (F N) s N) := by
  obtain ⟨Kr, hKr0, hKr⟩ := cut_Kforce_rpow43_pair_le_of_decay hF hα hα2
  obtain ⟨M2, hM20, hM2⟩ := cut_sum_one_add_velocity_sq_le_of_decay hF
  obtain ⟨C2, hC20, hC2⟩ := cut_jb_pow_moment_of_decay hF 2
  let M : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ) * (2 + M2 + Kr)
  have hM0 : 0 ≤ M := by
    dsimp [M]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith
  refine ⟨M, 2, hM0, ?_⟩
  intro s hs N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let μ := productLaw (F N) s N
  have hprobv : IsProbabilityMeasure (vlasovMeasure (F N) s) := hF.probability N hN s hs
  haveI := hprobv
  have hprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (F N) s)
    infer_instance
  haveI := hprob
  let V : Config N → ℝ := fun Z => ∑ k : Fin N, ‖velocity (Z k)‖
  let A : Config N → ℝ := fun Z => ∑ k : Fin N, ‖newtonAccel α N Z k‖
  let S0 : Config N → ℝ := fun Z => ∑ k : Fin N, (1 + ‖velocity (Z k)‖)
  have hVnn : ∀ Z, 0 ≤ V Z := fun Z =>
    Finset.sum_nonneg fun k _ => norm_nonneg _
  have hAnn : ∀ Z, 0 ≤ A Z := fun Z =>
    Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS0nn : ∀ Z, 0 ≤ S0 Z := fun Z =>
    Finset.sum_nonneg fun k _ => by positivity
  have hVmeas : Measurable V := measurable_velocity_sum
  have hAmeas : Measurable A := measurable_accelSum
  have hS0meas : Measurable S0 := by
    unfold S0
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.add (((continuous_snd.measurable).comp (measurable_pi_apply k)).norm)
  have hS0sq_int : Integrable (fun Z : Config N => (S0 Z) ^ 2) μ := by
    have hjmom := hC2 N hN s hs
    have hjb_int : ∀ p : Fin N,
        Integrable (fun Z : Config N => japaneseBracket (Z p) ^ 2) μ := by
      intro p
      change Integrable (fun Z : Fin N → Phase =>
        (fun z : Phase => japaneseBracket z ^ 2) (Z p))
        (Measure.pi (fun _ : Fin N => vlasovMeasure (F N) s))
      exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure (F N) s)
        (f := fun z : Phase => japaneseBracket z ^ 2) hjmom.1
    have hdom_int : Integrable (fun Z : Config N =>
        4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun p _ => hjb_int p).const_mul _
    refine hdom_int.mono' (hS0meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with Z
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin N => (1 + ‖velocity (Z p)‖))
    have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
    rw [hcard] at hsq
    have hpoint : (S0 Z) ^ 2 ≤
        4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2 := by
      calc (S0 Z) ^ 2
          ≤ (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2 := hsq
        _ ≤ (N : ℝ) * ∑ p : Fin N, (2 * japaneseBracket (Z p)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
              (Nat.cast_nonneg N)
            exact pow_le_pow_left₀ (by positivity) (one_add_velocity_le_two_jb (Z p)) 2
        _ = (N : ℝ) * (4 * ∑ p : Fin N, japaneseBracket (Z p) ^ 2) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ = 4 * (N : ℝ) * ∑ p : Fin N, japaneseBracket (Z p) ^ 2 := by ring
    rw [Real.norm_of_nonneg (sq_nonneg (S0 Z))]
    exact hpoint
  have hcrudeEq : ∀ Z, crudeH α Z = 1 + V Z + A Z := by
    intro Z
    dsimp [crudeH, V, A]
    rw [Finset.sum_add_distrib]
    ring
  have hcrude_meas : Measurable (fun Z : Config N => crudeH α Z) := measurable_crudeH
  have hpow_meas : Measurable (fun Z : Config N => (crudeH α Z) ^ (4 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).measurable.comp hcrude_meas
  -- velocity sum bound
  have hVleS0 : ∀ Z, V Z ≤ S0 Z := by
    intro Z
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [norm_nonneg (velocity (Z k))]
  have hS0pow : ∀ Z, (S0 Z) ^ (4 / 3 : ℝ) ≤ 1 + (S0 Z) ^ 2 := by
    intro Z
    have h0 := hS0nn Z
    by_cases hle : S0 Z ≤ 1
    · have hpow : (S0 Z) ^ (4 / 3 : ℝ) ≤ (1 : ℝ) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow h0 hle (by norm_num)
      rw [Real.one_rpow] at hpow
      nlinarith [sq_nonneg (S0 Z)]
    · have h1 : 1 ≤ S0 Z := le_of_not_ge hle
      have hpow : (S0 Z) ^ (4 / 3 : ℝ) ≤ (S0 Z) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have htwo : (S0 Z) ^ (2 : ℝ) = (S0 Z) ^ 2 := Real.rpow_two _
      rw [htwo] at hpow
      linarith
  have hVpow_le : ∀ Z, (V Z) ^ (4 / 3 : ℝ) ≤ 1 + (S0 Z) ^ 2 := by
    intro Z
    calc (V Z) ^ (4 / 3 : ℝ) ≤ (S0 Z) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow (hVnn Z) (hVleS0 Z) (by norm_num)
      _ ≤ 1 + (S0 Z) ^ 2 := hS0pow Z
  have hVpow_meas : Measurable (fun Z : Config N => (V Z) ^ (4 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).measurable.comp hVmeas
  have hVpow_int : Integrable (fun Z : Config N => (V Z) ^ (4 / 3 : ℝ)) μ := by
    have hbound_int : Integrable (fun Z : Config N => 1 + (S0 Z) ^ 2) μ :=
      (integrable_const (1 : ℝ)).add hS0sq_int
    refine hbound_int.mono' hVpow_meas.aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVnn Z) _)]
    exact hVpow_le Z
  have hV_integral_le : ∫ Z : Config N, (V Z) ^ (4 / 3 : ℝ) ∂μ ≤ 1 + M2 * (N : ℝ) ^ 2 := by
    have hbound_int : Integrable (fun Z : Config N => 1 + (S0 Z) ^ 2) μ :=
      (integrable_const (1 : ℝ)).add hS0sq_int
    have hmono := integral_mono hVpow_int hbound_int hVpow_le
    have hS0_le : ∫ Z : Config N, (S0 Z) ^ 2 ∂μ ≤ M2 * (N : ℝ) ^ 2 := by
      simpa [μ, S0] using hM2 N hN s hs
    have hIntegralRHS : ∫ Z : Config N, (1 + (S0 Z) ^ 2) ∂μ =
        (∫ Z : Config N, (1 : ℝ) ∂μ) + ∫ Z : Config N, (S0 Z) ^ 2 ∂μ :=
      integral_add (integrable_const (1 : ℝ)) hS0sq_int
    have hIntOne : ∫ Z : Config N, (1 : ℝ) ∂μ = 1 := by
      rw [integral_const]; simp
    rw [hIntegralRHS, hIntOne] at hmono
    linarith
  -- acceleration sum bound
  have hacc_pow_le : ∀ (Z : Config N),
      (A Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k : Fin N,
          (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) := by
    intro Z
    have hsum_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ‖newtonAccel α N Z k‖ := fun k _ => norm_nonneg _
    have h := RieszChaos.ProofsB.S10.R1.rpow43_finset_sum_le
      (Finset.univ : Finset (Fin N))
      (fun k : Fin N => ‖newtonAccel α N Z k‖) hsum_nn
    have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
    simpa [A, hcard] using h
  have haccF_meas : ∀ k : Fin N, Measurable (fun Z : Config N =>
      (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) := by
    intro k
    exact (Real.continuous_rpow_const (by norm_num)).measurable.comp
      ((RieszChaos.ProofsB.S10.measurable_newtonAccel (α := α) N k).norm)
  have haccF_lintegral : ∀ k : Fin N,
      ∫⁻ Z : Config N,
          ENNReal.ofReal ((‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal Kr := by
    intro k
    exact norm_newtonAccel_rpow43_lintegral_le (f := F N) (s := s) hN k hKr0
      (fun a b hab => hKr N hN s hs a b hab)
  have haccF_integrable : ∀ k : Fin N,
      Integrable (fun Z : Config N => (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) μ := by
    intro k
    refine ⟨(haccF_meas k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun Z =>
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact lt_of_le_of_lt (haccF_lintegral k) ENNReal.ofReal_lt_top
  have haccF_integral_le : ∀ k : Fin N,
      ∫ Z : Config N, (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) ∂μ ≤ Kr := by
    intro k
    exact RieszChaos.ProofsB.S10.M1.integral_rpow_le_of_lintegral
      (f := fun Z : Config N => ‖newtonAccel α N Z k‖)
      (μ := μ) (p := (4 / 3 : ℝ)) (C := Kr) (by norm_num)
      ((RieszChaos.ProofsB.S10.measurable_newtonAccel (α := α) N k).norm)
      (fun Z => norm_nonneg _) hKr0 (haccF_lintegral k)
  have haccpow_meas : Measurable (fun Z : Config N => (A Z) ^ (4 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).measurable.comp hAmeas
  have hRHS_meas : Measurable (fun Z : Config N =>
      (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k : Fin N,
        (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ => haccF_meas k)
  have hRHS_int : Integrable (fun Z : Config N =>
      (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k : Fin N,
        (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) μ :=
    (integrable_finsetSum Finset.univ (fun k _ => haccF_integrable k)).const_mul _
  have hApow_int : Integrable (fun Z : Config N => (A Z) ^ (4 / 3 : ℝ)) μ := by
    refine hRHS_int.mono' haccpow_meas.aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hAnn Z) _)]
    exact hacc_pow_le Z
  have hA_integral_le : ∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ ≤
      (N : ℝ) ^ (4 / 3 : ℝ) * Kr := by
    have hmono := integral_mono hApow_int hRHS_int hacc_pow_le
    have hIntegralRHS : ∫ Z : Config N,
        ((N : ℝ) ^ (1 / 3 : ℝ) * ∑ k : Fin N,
          (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ)) ∂μ =
        (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k : Fin N,
          ∫ Z : Config N, (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) ∂μ := by
      rw [integral_const_mul]
      congr 1
      exact integral_finsetSum Finset.univ (fun k _ => haccF_integrable k)
    rw [hIntegralRHS] at hmono
    have hsum_bound : ∑ k : Fin N,
        ∫ Z : Config N, (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) ∂μ ≤
        (N : ℝ) * Kr := by
      calc ∑ k : Fin N,
            ∫ Z : Config N, (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) ∂μ
          ≤ ∑ _k : Fin N, Kr := Finset.sum_le_sum fun k _ => haccF_integral_le k
        _ = (N : ℝ) * Kr := by simp
    have hpowmul : (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr) =
        (N : ℝ) ^ (4 / 3 : ℝ) * Kr := by
      have h1 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
        calc (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ)
            = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 / 3 : ℝ) + 1) := by rw [Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (4 / 3 : ℝ) := by norm_num
      calc (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr)
          = ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ)) * Kr := by ring
        _ = (N : ℝ) ^ (4 / 3 : ℝ) * Kr := by rw [h1]
    have hcoeff0 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
    calc ∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ
        ≤ (N : ℝ) ^ (1 / 3 : ℝ) * ∑ k : Fin N,
            ∫ Z : Config N, (‖newtonAccel α N Z k‖) ^ (4 / 3 : ℝ) ∂μ := hmono
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * Kr) :=
          mul_le_mul_of_nonneg_left hsum_bound hcoeff0
      _ = (N : ℝ) ^ (4 / 3 : ℝ) * Kr := hpowmul
  -- combine
  have hcrude_pow_le : ∀ Z,
      (crudeH α Z) ^ (4 / 3 : ℝ) ≤
        (3 : ℝ) ^ (1 / 3 : ℝ) *
          (1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ)) := by
    intro Z
    rw [hcrudeEq Z]
    have h := rpow43_three_le (x := 1) (y := V Z) (z := A Z) zero_le_one (hVnn Z) (hAnn Z)
    simpa [Real.one_rpow, add_assoc] using h
  have hconst_int : Integrable (fun _ : Config N => (1 : ℝ)) μ :=
    integrable_const (1 : ℝ)
  have hRHS2_int : Integrable (fun Z : Config N =>
      1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ)) μ :=
    (hconst_int.add hVpow_int).add hApow_int
  have hcrude_pow_int : Integrable (fun Z : Config N =>
      (crudeH α Z) ^ (4 / 3 : ℝ)) μ := by
    have hRHS3_int : Integrable (fun Z : Config N =>
        (3 : ℝ) ^ (1 / 3 : ℝ) *
          (1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ))) μ :=
      hRHS2_int.const_mul _
    refine hRHS3_int.mono' hpow_meas.aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (crudeH_nonneg α Z) _)]
    exact hcrude_pow_le Z
  have hcrude_integral_bound :
      ∫ Z : Config N, (crudeH α Z) ^ (4 / 3 : ℝ) ∂μ ≤ M * (N : ℝ) ^ 2 := by
    have hRHS3_int : Integrable (fun Z : Config N =>
        (3 : ℝ) ^ (1 / 3 : ℝ) *
          (1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ))) μ :=
      hRHS2_int.const_mul ((3 : ℝ) ^ (1 / 3 : ℝ))
    have hmono := integral_mono hcrude_pow_int hRHS3_int hcrude_pow_le
    have hIntegralRHS : ∫ Z : Config N,
        ((3 : ℝ) ^ (1 / 3 : ℝ) *
          (1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ))) ∂μ =
        (3 : ℝ) ^ (1 / 3 : ℝ) *
          (1 + (∫ Z : Config N, (V Z) ^ (4 / 3 : ℝ) ∂μ) +
            (∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ)) := by
      rw [integral_const_mul]
      congr 1
      have hsplit : ∫ Z : Config N,
          (1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ)) ∂μ =
          (∫ Z : Config N, (1 : ℝ) ∂μ) +
            (∫ Z : Config N, (V Z) ^ (4 / 3 : ℝ) ∂μ) +
            (∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ) := by
        have h1 := integral_add
          (f := fun Z : Config N => 1 + (V Z) ^ (4 / 3 : ℝ))
          (g := fun Z : Config N => (A Z) ^ (4 / 3 : ℝ))
          (hconst_int.add hVpow_int) hApow_int
        have h2 := integral_add
          (f := fun _ : Config N => (1 : ℝ))
          (g := fun Z : Config N => (V Z) ^ (4 / 3 : ℝ))
          hconst_int hVpow_int
        calc ∫ Z : Config N,
              (1 + (V Z) ^ (4 / 3 : ℝ) + (A Z) ^ (4 / 3 : ℝ)) ∂μ
            = (∫ Z : Config N, (1 + (V Z) ^ (4 / 3 : ℝ)) ∂μ) +
                ∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ := h1
          _ = ((∫ Z : Config N, (1 : ℝ) ∂μ) +
                ∫ Z : Config N, (V Z) ^ (4 / 3 : ℝ) ∂μ) +
                ∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ := by rw [h2]
      have hIntOne : ∫ Z : Config N, (1 : ℝ) ∂μ = 1 := by
        rw [integral_const]; simp
      rw [hsplit, hIntOne]
    rw [hIntegralRHS] at hmono
    have hA_le : ∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ ≤ (N : ℝ) ^ 2 * Kr := by
      refine le_trans hA_integral_le ?_
      have hpow43le : (N : ℝ) ^ (4 / 3 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hN1
          (by norm_num : (4 / 3 : ℝ) ≤ 2)
        simpa [Real.rpow_two] using h
      exact mul_le_mul_of_nonneg_right hpow43le hKr0
    have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one hN1 2
      simpa using this
    have hinner : 1 + (∫ Z : Config N, (V Z) ^ (4 / 3 : ℝ) ∂μ) +
          (∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ) ≤
        (2 + M2 + Kr) * (N : ℝ) ^ 2 := by
      have hVle := hV_integral_le
      have hAle := hA_le
      have hM2N : M2 ≤ M2 * (N : ℝ) ^ 2 := by
        calc M2 = M2 * 1 := (mul_one _).symm
          _ ≤ M2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hN2_ge1 hM20
      have hKrN : Kr ≤ Kr * (N : ℝ) ^ 2 := by
        calc Kr = Kr * 1 := (mul_one _).symm
          _ ≤ Kr * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hN2_ge1 hKr0
      nlinarith
    calc ∫ Z : Config N, (crudeH α Z) ^ (4 / 3 : ℝ) ∂μ
        ≤ (3 : ℝ) ^ (1 / 3 : ℝ) *
            (1 + (∫ Z : Config N, (V Z) ^ (4 / 3 : ℝ) ∂μ) +
              (∫ Z : Config N, (A Z) ^ (4 / 3 : ℝ) ∂μ)) := hmono
      _ ≤ (3 : ℝ) ^ (1 / 3 : ℝ) *
            ((2 + M2 + Kr) * (N : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by norm_num) _)
      _ = M * (N : ℝ) ^ 2 := by dsimp [M]; ring
  have hl43_eq : ∫⁻ Z : Config N,
        ENNReal.ofReal ((crudeH α Z) ^ (4 / 3 : ℝ)) ∂μ =
      ENNReal.ofReal (∫ Z : Config N, (crudeH α Z) ^ (4 / 3 : ℝ) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hcrude_pow_int
      (Eventually.of_forall fun Z => Real.rpow_nonneg (crudeH_nonneg α Z) _)).symm
  constructor
  · rw [hl43_eq]
    have hboundPow : ∫ Z : Config N, (crudeH α Z) ^ (4 / 3 : ℝ) ∂μ ≤
        M * (N : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact hcrude_integral_bound
    exact ENNReal.ofReal_le_ofReal hboundPow
  · have hlepow : ∀ Z : Config N, crudeH α Z ≤ (crudeH α Z) ^ (4 / 3 : ℝ) := by
      intro Z
      have h1 : 1 ≤ crudeH α Z := by
        dsimp [crudeH]
        have hnn : 0 ≤ ∑ k : Fin N,
            (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
          Finset.sum_nonneg fun k _ => by positivity
        linarith
      have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
      simpa [Real.rpow_one] using h
    refine hcrude_pow_int.mono' hcrude_meas.aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (crudeH_nonneg α Z)]
    exact hlepow Z

end RieszChaos.ProofsB.CutBIII
