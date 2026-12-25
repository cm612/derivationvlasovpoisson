module

public import RieszChaos.ProofsB.Target2Close
public import RieszChaos.ProofsB.ScalingArithmetic
public import RieszChaos.ProofsB.LpArithmetic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.M15

noncomputable section

theorem m16T2_formula_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ref : PathLossReference) (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W M) →
        ∀ (N : ℕ), 2 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a →
          ∀ m : ℕ, 1 ≤ m → IsCbOneBound (a s) ((m : ℝ) ^ 4) →
            (Integrable (fun Z : Config N =>
                |truncatedTransportFormula (N := N) f Φ a s Z| ^ (3 / 2 : ℝ))
              (referenceLaw f W N ref s)) ∧
            configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
                (fun Z : Config N => truncatedTransportFormula (N := N) f Φ a s Z)
              ≤ C * (m : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
  intro M hMpos
  obtain ⟨CLP, hCLP0, hCLP⟩ := m4HRc_Lp_bound hbase hframe M hMpos
  obtain ⟨Cm, hCm0, hCm⟩ := m4_HR_means_ref hbase hframe
  obtain ⟨Cρ, hCρ0, hρ⟩ := pl_spatialDensity_bound hbase
  obtain ⟨Cs, hCs0, hCs⟩ := plcSingleR_bound_m10 hbase hframe
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  let Cpair : ℝ := (4 * CLP) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3)
  let Crow : ℝ := 3 * Cm * (3 + 5 * M)
  let Csin : ℝ := 2 * Cs
  let Cfin : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3) * (Cpair + Crow) +
      (2 : ℝ) ^ ((1 : ℝ) / 3) * Csin
  have hCpair0 : 0 ≤ Cpair := by positivity
  have hCrow0 : 0 ≤ Crow := by dsimp [Crow]; positivity
  have hCsin0 : 0 ≤ Csin := by dsimp [Csin]; positivity
  have hCfin0 : 0 ≤ Cfin := by positivity
  refine ⟨Cfin, hCfin0, ?_⟩
  intro ref W hWc N hN S hS s hsI a ha m hm hA
  classical
  let A : ℝ := (m : ℝ) ^ 4
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA' : IsCbOneBound (a s) A := by simpa [A] using hA
  let q : Phase → ℝ := referenceOneParticleDensity f W N ref s
  let r0 : ℝ := (N : ℝ) ^ (-(3 : ℝ))
  let μ : Measure Phase := oneParticleMeasure q
  let p : ℝ := (3 : ℝ) / 2
  have hp1 : 1 ≤ p := by dsimp [p]; norm_num
  have hp2 : p ≤ 2 := by dsimp [p]; norm_num
  have hp0 : 0 < p := by dsimp [p]; norm_num
  have hsT : s ∈ profileTimeInterval T := ⟨hsI.1, by linarith [hsI.2, hbase.hT]⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
  have hr0pos : 0 < r0 := by
    dsimp [r0]
    exact Real.rpow_pos_of_pos hNposR _
  have hr0le1 : r0 ≤ 1 := by
    dsimp [r0]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N by omega)) ?_
    norm_num
  have hM0 : 0 ≤ M := le_of_lt hMpos
  have hCρs : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ :=
    fun y => hρ s hsT y
  obtain ⟨hqmeas, hqprob, hmarg⟩ :=
    m4_ref_q_data hbase hsT hN hM0 hWc hCρ0 hCρs
  haveI hμprob : IsProbabilityMeasure μ := hqprob
  let Mq : ℝ := Cρ + M
  have hMq0 : 0 ≤ Mq := by dsimp [Mq]; linarith
  have hmarg' : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤
      ENNReal.ofReal Mq := by
    intro x
    simpa [q, Mq] using hmarg x
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let B : ℝ := Cm * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ))
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hrlog : 0 ≤ Real.log (2 / r0) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hr0pos]
      linarith
    have h1 : 0 ≤ 1 + M * Real.log (2 / r0) := by positivity
    have h2 : 0 ≤ (1 + M * Real.log (2 / r0)) / (N : ℝ) := by positivity
    positivity
  have hMeanData := hCm s hsT a A hA' r0 hr0pos hr0le1 N hN ref W M hMpos hWc
  have hmean2 : ∀ z : Phase, |∫ w : Phase, m2HR f Φ r0 s a z w ∂μ| ≤ B := by
    intro z
    have h := hMeanData.1 z
    simpa [q, μ, B] using h
  have hmean1 : ∀ z' : Phase, |∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ| ≤ B := by
    intro z'
    have h := hMeanData.2 z'
    simpa [q, μ, B] using h
  have hHRmeas : Measurable (Function.uncurry (m2HR f Φ r0 s a)) :=
    m2HR_uncurry_measurable hbase hframe hsT hA' r0
  have hHR32_data := m2HR_rpow_integrable_integral_le hbase hframe hsT hA'
    hqmeas hχ hr0pos hr0le1 hMq0 hmarg'
  have hHR32_int : Integrable (fun qq : Phase × Phase =>
      |m2HR f Φ r0 s a qq.1 qq.2| ^ ((3 : ℝ) / 2)) (μ.prod μ) := by
    simpa [q, μ, p] using hHR32_data.1
  have hHR_int : Integrable (fun qq : Phase × Phase => m2HR f Φ r0 s a qq.1 qq.2)
      (μ.prod μ) := by
    have hmajor : Integrable (fun qq : Phase × Phase =>
        (1 : ℝ) + |m2HR f Φ r0 s a qq.1 qq.2| ^ ((3 : ℝ) / 2)) (μ.prod μ) :=
      (integrable_const (μ := μ.prod μ) (1 : ℝ)).add hHR32_int
    have hmeas' : AEStronglyMeasurable (fun qq : Phase × Phase =>
        m2HR f Φ r0 s a qq.1 qq.2) (μ.prod μ) :=
      hHRmeas.aestronglyMeasurable
    refine Integrable.mono' hmajor hmeas' (Filter.Eventually.of_forall fun qq => ?_)
    rw [Real.norm_eq_abs]
    exact real_le_one_add_rpow_three_half (abs_nonneg _)
  let row : Phase → ℝ := fun z => ∫ w : Phase, m2HR f Φ r0 s a z w ∂μ
  let col : Phase → ℝ := fun z' => ∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ
  let bar : ℝ := ∫ w : Phase, row w ∂μ
  let E : Phase → Phase → ℝ := fun z z' => row z + col z' - bar
  have hrow_int : Integrable row μ := by
    dsimp [row]
    simpa [Function.uncurry] using hHR_int.integral_prod_left
  have hbar_bound : |bar| ≤ B := by
    dsimp [bar]
    have hnorm := norm_integral_le_integral_norm (μ := μ) (f := row)
    have hle : (∫ w : Phase, ‖row w‖ ∂μ) ≤ ∫ _w : Phase, B ∂μ := by
      refine integral_mono_ae hrow_int.norm (integrable_const (μ := μ) B)
        (Filter.Eventually.of_forall fun w => ?_)
      simpa [Real.norm_eq_abs, row] using hmean2 w
    have hconst : (∫ _w : Phase, B ∂μ) = B := by
      rw [integral_const]
      simp
    calc |bar| = ‖∫ w : Phase, row w ∂μ‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ w : Phase, ‖row w‖ ∂μ := hnorm
      _ ≤ B := by rw [← hconst]; exact hle
  have hsecs := m16T2_m4HRc_sections hbase hframe hsT hA' hr0pos hr0le1 hMq0 hB0
    hqmeas hmarg' hmean2 hmean1 hbar_bound
  have hcent := m4HRc_separatelyCentred hbase hframe hsT hA' hqmeas hχ
    hr0pos hr0le1 hMq0 hmarg'
  have hHRc_LP := hCLP s hsT a A hA' N hN ref W hWc
  have hK_int : Integrable (fun qq : Phase × Phase =>
      |m4HRc f Φ r0 s a q qq.1 qq.2| ^ ((3 : ℝ) / 2)) (μ.prod μ) := by
    simpa [q, r0, μ, p] using hHRc_LP.1
  have hK_le : (∫ qq : Phase × Phase,
      |m4HRc f Φ r0 s a q qq.1 qq.2| ^ ((3 : ℝ) / 2) ∂(μ.prod μ)) ≤
      CLP * A ^ ((3 : ℝ) / 2) * (1 + Real.log (N : ℝ)) := by
    simpa [q, r0, μ, p] using hHRc_LP.2
  have hK_meas : Measurable (Function.uncurry (m4HRc f Φ r0 s a q)) :=
    m16T2_m4HRc_uncurry_measurable hbase hframe hsT hA' r0 hqmeas
  have hOff := offdiagPairSum_rpow_integral_le (X := Phase) (μ := μ) (p := p)
    hp1 hp2 hK_meas hK_int hsecs.1 hsecs.2 hcent.1 hcent.2 N
  have hLaw : referenceLaw f W N ref s = Measure.pi (fun _ : Fin N => μ) := by
    dsimp [referenceLaw, productMeasure, referenceOneParticleMeasure, μ, q]
  haveI hLawFinite : IsFiniteMeasure (referenceLaw f W N ref s) :=
    ⟨by rw [hLaw]; simp⟩
  haveI hLawProb : IsProbabilityMeasure (referenceLaw f W N ref s) := by
    rw [hLaw]; infer_instance
  have hOff_int : Integrable (fun Z : Config N =>
      |offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z| ^ p)
      (referenceLaw f W N ref s) := by
    rw [hLaw]
    exact hOff.1
  have hOff_le : (∫ Z : Config N,
      |offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z| ^ p
        ∂(referenceLaw f W N ref s)) ≤
      4 * (N : ℝ) ^ 2 * (CLP * A ^ ((3 : ℝ) / 2) * (1 + Real.log (N : ℝ))) := by
    rw [hLaw]
    exact hOff.2.trans (mul_le_mul_of_nonneg_left hK_le (by positivity))
  let g1 : Config N → ℝ := fun Z => (N : ℝ) ^ (-(3 / 2 : ℝ)) *
    offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z
  let g2 : Config N → ℝ := fun Z => (N : ℝ) ^ (-(3 / 2 : ℝ)) *
    offdiagPairSum (X := Phase) (n := N) E Z
  let g3 : Config N → ℝ := fun Z => (N : ℝ) ^ (-(3 / 2 : ℝ)) *
    (∑ i : Fin N, plcSingleR f Φ s a (Z i))
  have hc3pos : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hNposR) _
  have hg1_meas : Measurable g1 := by
    dsimp [g1]
    have hO : Measurable (fun Z : Config N =>
        offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z) := by
      simpa using measurable_offdiagPairSum (X := Phase) (n := N) hK_meas
    exact measurable_const.mul hO
  have hrow_meas : Measurable row := by
    dsimp [row]
    simpa [Function.uncurry] using
      (hHRmeas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hcol_meas : Measurable col := by
    dsimp [col]
    simpa [Function.uncurry] using
      (hHRmeas.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hE_meas : Measurable (Function.uncurry E) := by
    have hEq : Function.uncurry E = fun qq : Phase × Phase =>
        row qq.1 + col qq.2 - bar := by
      funext qq; rfl
    rw [hEq]
    exact ((hrow_meas.comp measurable_fst).add (hcol_meas.comp measurable_snd)).sub measurable_const
  have hg2_meas : Measurable g2 := by
    dsimp [g2]
    have hO : Measurable (fun Z : Config N =>
        offdiagPairSum (X := Phase) (n := N) E Z) := by
      simpa using measurable_offdiagPairSum (X := Phase) (n := N) hE_meas
    exact measurable_const.mul hO
  have hSR_meas : Measurable (fun Z : Config N =>
      ∑ i : Fin N, plcSingleR f Φ s a (Z i)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (plcSingleR_measurable hbase hframe hsT hA').comp (measurable_pi_apply i)
  have hg3_meas : Measurable g3 := by
    dsimp [g3]
    exact measurable_const.mul hSR_meas
  have htrun_eq_fun := m16T2_truncated_eq_indicator hbase hframe hN hS hsI ha hA'
    (W := W) (ref := ref)
  have htrun_point : ∀ Z : Config N, truncatedTransportFormula (N := N) f Φ a s Z =
      if minSeparationAtLeast r0 Z then g1 Z + g2 Z + g3 Z else 0 := by
    intro Z
    have h := congrFun htrun_eq_fun Z
    simpa [q, r0, μ, row, col, bar, E, g1, g2, g3] using h
  have htrun_meas : Measurable (truncatedTransportFormula (N := N) f Φ a s) := by
    have hfun : truncatedTransportFormula (N := N) f Φ a s =
        fun Z : Config N => if minSeparationAtLeast r0 Z then g1 Z + g2 Z + g3 Z else 0 := by
      funext Z; exact htrun_point Z
    rw [hfun]
    exact Measurable.ite (m16T2_measurableSet_minSeparationAtLeast r0)
      ((hg1_meas.add hg2_meas).add hg3_meas) measurable_const
  have htrun_abs_le : ∀ Z : Config N,
      |truncatedTransportFormula (N := N) f Φ a s Z| ≤
        |g1 Z| + |g2 Z| + |g3 Z| := by
    intro Z
    rw [htrun_point Z]
    by_cases hsep : minSeparationAtLeast r0 Z
    · rw [if_pos hsep]
      calc |g1 Z + g2 Z + g3 Z| = |(g1 Z + g2 Z) + g3 Z| := rfl
        _ ≤ |g1 Z + g2 Z| + |g3 Z| := abs_add_le _ _
        _ ≤ |g1 Z| + |g2 Z| + |g3 Z| := by
            have := abs_add_le (g1 Z) (g2 Z); linarith
    · rw [if_neg hsep]
      simp only [abs_zero]
      positivity
  -- g1 norm bound
  have hg1_int : Integrable (fun Z : Config N => |g1 Z| ^ p)
      (referenceLaw f W N ref s) := by
    have hpow_eq : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) =
        (N : ℝ) ^ (-(9 / 4 : ℝ)) := by
      rw [← Real.rpow_mul (le_of_lt hNposR)]
      congr 1
      norm_num
    have h := hOff_int.const_mul (((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p)
    refine h.congr (Filter.Eventually.of_forall fun Z => ?_)
    dsimp [g1]
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg hc3pos]
  have hg1_lp : lpNorm (referenceLaw f W N ref s) p g1 ≤
      Cpair * A * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    have hc_abs : |(N : ℝ) ^ (-(3 / 2 : ℝ))| = (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
      abs_of_nonneg hc3pos
    have hlp1 : lpNorm (referenceLaw f W N ref s) p g1 =
        (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          lpNorm (referenceLaw f W N ref s) p
            (fun Z : Config N =>
              offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z) := by
      dsimp [g1]
      rw [lpNorm_const_mul _ hp0]
      rw [hc_abs]
    rw [hlp1]
    have hOff_int_D : Integrable (fun Z : Config N =>
        |offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z| ^ p)
        (referenceLaw f W N ref s) := hOff_int
    have hLpOff : lpNorm (referenceLaw f W N ref s) p
        (fun Z : Config N =>
          offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z) ≤
        (4 * (N : ℝ) ^ 2 * (CLP * A ^ ((3 : ℝ) / 2) *
          (1 + Real.log (N : ℝ)))) ^ (1 / p) := by
      unfold RieszChaos.M15.lpNorm
      exact Real.rpow_le_rpow
        (integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg _) _)
        hOff_le (by positivity : (0 : ℝ) ≤ 1 / p)
    have hstep := mul_le_mul_of_nonneg_left hLpOff hc3pos
    refine hstep.trans ?_
    have hscalar := m16T2_pair_scalar_bound (C := CLP) (A := A) hN2R hCLP0 hA0
    have hpow_eq : (1 : ℝ) / p = (1 / ((3 : ℝ) / 2)) := by dsimp [p]
    rw [hpow_eq]
    have hL : (N : ℝ) ^ (-(3 / 2 : ℝ)) *
        (4 * (N : ℝ) ^ 2 * (CLP * A ^ ((3 : ℝ) / 2) * (1 + Real.log (N : ℝ)))) ^
          (1 / ((3 : ℝ) / 2))
        = (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          (4 * (N : ℝ) ^ 2 * CLP * A ^ ((3 : ℝ) / 2) * (1 + Real.log (N : ℝ))) ^
            (1 / ((3 : ℝ) / 2)) := by
      congr 2
      ring
    have hR : (4 * CLP) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) * A *
        (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3)
        = Cpair * A * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
      dsimp [Cpair]
    rw [hL, hR]
    exact hscalar
  -- g2 norm bound
  have hE_abs : ∀ z z' : Phase, |E z z'| ≤ 3 * B := by
    intro z z'
    have h1 : |row z| ≤ B := by simpa [row] using hmean2 z
    have h2 : |col z'| ≤ B := by simpa [col] using hmean1 z'
    have h3 := hbar_bound
    dsimp [E]
    have h4 : |row z + col z' - bar| ≤ |row z| + |col z'| + |bar| := by
      calc |row z + col z' - bar| ≤ |row z + col z'| + |bar| := abs_sub _ _
        _ ≤ |row z| + |col z'| + |bar| := by
            have := abs_add_le (row z) (col z')
            linarith
    linarith
  have hoffE_abs : ∀ Z : Config N,
      |offdiagPairSum (X := Phase) (n := N) E Z| ≤ 3 * (N : ℝ) ^ 2 * B := by
    intro Z
    unfold offdiagPairSum
    calc |∑ i : Fin N, ∑ j : Fin N, if i ≠ j then E (Z i) (Z j) else 0|
        ≤ ∑ i : Fin N,
            |∑ j : Fin N, if i ≠ j then E (Z i) (Z j) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            |if i ≠ j then E (Z i) (Z j) else 0| := by
          refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, (3 * B) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i ≠ j
          · simp [hij]; exact hE_abs (Z i) (Z j)
          · simp [hij]; linarith
      _ = 3 * (N : ℝ) ^ 2 * B := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
  have hg2_pt : ∀ Z : Config N, |g2 Z| ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := by
    intro Z
    have h := hoffE_abs Z
    dsimp [g2]
    rw [abs_mul, abs_of_nonneg hc3pos]
    have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (3 * (N : ℝ) ^ 2 * B) =
        3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := by
      have hNsq2 : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ 2 =
          (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ ((2 : ℕ) : ℝ) by
          exact (Real.rpow_natCast (N : ℝ) 2).symm]
        rw [← Real.rpow_add hNposR]
        congr 1
        norm_num
      calc (N : ℝ) ^ (-(3 / 2 : ℝ)) * (3 * (N : ℝ) ^ 2 * B)
          = ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ 2) * (3 * B) := by ring
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) * (3 * B) := by rw [hNsq2]
        _ = 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := by ring
    calc (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          |offdiagPairSum (X := Phase) (n := N) E Z|
        ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) * (3 * (N : ℝ) ^ 2 * B) :=
          mul_le_mul_of_nonneg_left h hc3pos
      _ = 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := hpow
  have hCg2_nonneg : 0 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := by positivity
  have hg2_int : Integrable (fun Z : Config N => |g2 Z| ^ p)
      (referenceLaw f W N ref s) := by
    have hmajor : Integrable (fun _ : Config N =>
        (3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B) ^ p) (referenceLaw f W N ref s) :=
      integrable_const _
    have hmeas : AEStronglyMeasurable (fun Z : Config N => |g2 Z| ^ p)
        (referenceLaw f W N ref s) :=
      ((Real.continuous_rpow_const hp0.le).measurable.comp (continuous_abs.measurable.comp hg2_meas)).aestronglyMeasurable
    refine Integrable.mono' hmajor hmeas (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hg2_pt Z) hp0.le
  have hg2_lp : lpNorm (referenceLaw f W N ref s) p g2 ≤
      Crow * A * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    have hInt_le : (∫ Z : Config N, |g2 Z| ^ p ∂(referenceLaw f W N ref s)) ≤
        (3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B) ^ p := by
      have hmajor : Integrable (fun _ : Config N =>
          (3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B) ^ p) (referenceLaw f W N ref s) :=
        integrable_const _
      have h := integral_mono_ae hg2_int hmajor (Filter.Eventually.of_forall fun Z => ?_)
      · have hconst : (∫ _Z : Config N,
            (3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B) ^ p
              ∂(referenceLaw f W N ref s)) =
            (3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B) ^ p := by
          rw [integral_const]; simp
        rwa [hconst] at h
      · exact Real.rpow_le_rpow (abs_nonneg _) (hg2_pt Z) hp0.le
    have hlp_le : lpNorm (referenceLaw f W N ref s) p g2 ≤
        3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := by
      unfold RieszChaos.M15.lpNorm
      calc (∫ Z : Config N, |g2 Z| ^ p ∂(referenceLaw f W N ref s)) ^ (1 / p)
          ≤ ((3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow
              (integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg _) _)
              hInt_le (by positivity)
        _ = 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * B := by
            rw [← Real.rpow_mul hCg2_nonneg]
            have harg : p * (1 / p) = 1 := by field_simp [hp0.ne']
            rw [harg, Real.rpow_one]
    refine hlp_le.trans ?_
    have hrow_scalar := m16T2_row_scalar_bound (N := (N : ℝ))
      (Cm := Cm) (M := M) (A := A) hN2R hCm0 hM0 hA0
    dsimp [Crow, B, A, r0] at hrow_scalar ⊢
    convert hrow_scalar using 2 <;> ring
  -- g3 norm bound
  have hg3_pt : ∀ Z : Config N,
      |g3 Z| ≤ Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro Z
    dsimp [g3]
    rw [abs_mul, abs_of_nonneg hc3pos]
    have hsum : |∑ i : Fin N, plcSingleR f Φ s a (Z i)| ≤
        (N : ℝ) * (Cs * A) := by
      calc |∑ i : Fin N, plcSingleR f Φ s a (Z i)|
          ≤ ∑ i : Fin N, |plcSingleR f Φ s a (Z i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, (Cs * A) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact hCs s hsT a A hA' (Z i)
        _ = (N : ℝ) * (Cs * A) := by simp
    have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) * (Cs * A)) =
        Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hNsq : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) =
          (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ)
            = (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
          _ = (N : ℝ) ^ (-(3 / 2 : ℝ) + 1) := by
                rw [← Real.rpow_add hNposR]
          _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                congr 1
                norm_num
      calc (N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) * (Cs * A))
          = ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ)) * (Cs * A) := by ring
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Cs * A) := by rw [hNsq]
        _ = Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    calc (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          |∑ i : Fin N, plcSingleR f Φ s a (Z i)|
        ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) * (Cs * A)) :=
          mul_le_mul_of_nonneg_left hsum hc3pos
      _ = Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := hpow
  have hCg3_nonneg : 0 ≤ Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hg3_int : Integrable (fun Z : Config N => |g3 Z| ^ p)
      (referenceLaw f W N ref s) := by
    have hmajor : Integrable (fun _ : Config N =>
        (Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p) (referenceLaw f W N ref s) :=
      integrable_const _
    have hmeas : AEStronglyMeasurable (fun Z : Config N => |g3 Z| ^ p)
        (referenceLaw f W N ref s) :=
      ((Real.continuous_rpow_const hp0.le).measurable.comp (continuous_abs.measurable.comp hg3_meas)).aestronglyMeasurable
    refine Integrable.mono' hmajor hmeas (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hg3_pt Z) hp0.le
  have hg3_lp : lpNorm (referenceLaw f W N ref s) p g3 ≤
      Csin * A * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    have hInt_le : (∫ Z : Config N, |g3 Z| ^ p ∂(referenceLaw f W N ref s)) ≤
        (Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p := by
      have hmajor : Integrable (fun _ : Config N =>
          (Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p) (referenceLaw f W N ref s) :=
        integrable_const _
      have h := integral_mono_ae hg3_int hmajor (Filter.Eventually.of_forall fun Z => ?_)
      · have hconst : (∫ _Z : Config N,
            (Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p
              ∂(referenceLaw f W N ref s)) =
            (Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p := by
          rw [integral_const]; simp
        rwa [hconst] at h
      · exact Real.rpow_le_rpow (abs_nonneg _) (hg3_pt Z) hp0.le
    have hlp_le : lpNorm (referenceLaw f W N ref s) p g3 ≤
        Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      unfold RieszChaos.M15.lpNorm
      calc (∫ Z : Config N, |g3 Z| ^ p ∂(referenceLaw f W N ref s)) ^ (1 / p)
          ≤ ((Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow
              (integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg _) _)
              hInt_le (by positivity)
        _ = Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_mul hCg3_nonneg]
            have harg : p * (1 / p) = 1 := by field_simp [hp0.ne']
            rw [harg, Real.rpow_one]
    refine hlp_le.trans ?_
    have hhalf := RieszChaos.M15.rpow_half_le_critical_rate hN2R
    have hhalf' : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
      convert hhalf using 2 <;> norm_num
    have h1 : Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        Cs * A * (2 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
          (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hhalf' (by positivity)
    calc Cs * A * (N : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ Cs * A * (2 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
            (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3)) := h1
      _ = Csin * A * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
            (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
          dsimp [Csin]; ring
  -- combine
  have hg1abs_int : Integrable (fun Z : Config N => |(|g1 Z|)| ^ p) (referenceLaw f W N ref s) := by
    simpa [abs_abs] using hg1_int
  have hg2abs_int : Integrable (fun Z : Config N => |(|g2 Z|)| ^ p) (referenceLaw f W N ref s) := by
    simpa [abs_abs] using hg2_int
  have hg3abs_int : Integrable (fun Z : Config N => |(|g3 Z|)| ^ p) (referenceLaw f W N ref s) := by
    simpa [abs_abs] using hg3_int
  have hg1_abs_meas : Measurable (fun Z : Config N => |g1 Z|) :=
    continuous_abs.measurable.comp hg1_meas
  have hg2_abs_meas : Measurable (fun Z : Config N => |g2 Z|) :=
    continuous_abs.measurable.comp hg2_meas
  have hg3_abs_meas : Measurable (fun Z : Config N => |g3 Z|) :=
    continuous_abs.measurable.comp hg3_meas
  have h12abs := RieszChaos.M15.lpNorm_add_le (μ := referenceLaw f W N ref s)
    (p := p) hp1 hg1_abs_meas.aestronglyMeasurable hg2_abs_meas.aestronglyMeasurable
    hg1abs_int hg2abs_int
  have h123abs := RieszChaos.M15.lpNorm_add_le (μ := referenceLaw f W N ref s)
    (p := p) hp1 (hg1_abs_meas.add hg2_abs_meas).aestronglyMeasurable
    hg3_abs_meas.aestronglyMeasurable h12abs.1 hg3abs_int
  have htrun_int : Integrable (fun Z : Config N =>
      |truncatedTransportFormula (N := N) f Φ a s Z| ^ p)
      (referenceLaw f W N ref s) := by
    have hmeas : AEStronglyMeasurable (fun Z : Config N =>
        |truncatedTransportFormula (N := N) f Φ a s Z| ^ p)
        (referenceLaw f W N ref s) :=
      ((Real.continuous_rpow_const hp0.le).measurable.comp (continuous_abs.measurable.comp htrun_meas)).aestronglyMeasurable
    have hnonneg : ∀ Z : Config N, 0 ≤ |g1 Z| + |g2 Z| + |g3 Z| :=
      fun Z => by positivity
    have hmajor := h123abs.1
    refine Integrable.mono' hmajor hmeas (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    change |truncatedTransportFormula (N := N) f Φ a s Z| ^ p ≤
      abs (abs (g1 Z) + abs (g2 Z) + abs (g3 Z)) ^ p
    rw [show abs (abs (g1 Z) + abs (g2 Z) + abs (g3 Z)) =
        abs (g1 Z) + abs (g2 Z) + abs (g3 Z) from
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ abs (g1 Z) + abs (g2 Z) + abs (g3 Z))]
    exact Real.rpow_le_rpow (abs_nonneg _) (htrun_abs_le Z) hp0.le
  have hlp_trun_le : lpNorm (referenceLaw f W N ref s) p
      (truncatedTransportFormula (N := N) f Φ a s) ≤
      lpNorm (referenceLaw f W N ref s) p
        (fun Z : Config N => |g1 Z| + |g2 Z| + |g3 Z|) := by
    refine RieszChaos.M15.lpNorm_mono (μ := referenceLaw f W N ref s) hp0
      (g := truncatedTransportFormula (N := N) f Φ a s)
      (h := fun Z : Config N => |g1 Z| + |g2 Z| + |g3 Z|)
      htrun_abs_le (fun Z => by positivity) htrun_int ?_
    have hEq : (fun Z : Config N => (|g1 Z| + |g2 Z| + |g3 Z|) ^ p) =
        fun Z : Config N => |(|g1 Z| + |g2 Z| + |g3 Z|)| ^ p := by
      funext Z; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |g1 Z| + |g2 Z| + |g3 Z|)]
    rw [hEq]
    exact h123abs.1
  have hlp_sum_le : lpNorm (referenceLaw f W N ref s) p
      (fun Z : Config N => |g1 Z| + |g2 Z| + |g3 Z|) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (lpNorm (referenceLaw f W N ref s) p g1 +
        lpNorm (referenceLaw f W N ref s) p g2) +
      (2 : ℝ) ^ ((1 : ℝ) / 3) * lpNorm (referenceLaw f W N ref s) p g3 := by
    have h12b := h12abs.2
    have h123b := h123abs.2
    have hfac1 : (2 : ℝ) ^ (1 - 1 / p) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp [p]; norm_num
    have hfac2 : (2 : ℝ) ^ (1 - 1 / p) = (2 : ℝ) ^ ((1 : ℝ) / 3) := hfac1
    rw [hfac1] at h123b
    rw [hfac2] at h12b
    have h1 : lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g1 Z|) =
        lpNorm (referenceLaw f W N ref s) p g1 := by
      unfold RieszChaos.M15.lpNorm
      simp only [abs_abs]
    have h2 : lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g2 Z|) =
        lpNorm (referenceLaw f W N ref s) p g2 := by
      unfold RieszChaos.M15.lpNorm
      simp only [abs_abs]
    have h3 : lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g3 Z|) =
        lpNorm (referenceLaw f W N ref s) p g3 := by
      unfold RieszChaos.M15.lpNorm
      simp only [abs_abs]
    rw [h1, h2] at h12b
    rw [h3] at h123b
    have hpos1 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    have hstep : lpNorm (referenceLaw f W N ref s) p
        (fun Z : Config N => (|g1 Z| + |g2 Z|) + |g3 Z|) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 3) *
          (lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g1 Z| + |g2 Z|) +
            lpNorm (referenceLaw f W N ref s) p g3) := by
      have h123b' := h123b
      rw [show ((fun Z : Config N => |g1 Z|) + fun Z : Config N => |g2 Z|)
          = (fun Z : Config N => |g1 Z| + |g2 Z|) from rfl] at h123b'
      exact h123b'
    have hstep12 : lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g1 Z| + |g2 Z|) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 3) *
          (lpNorm (referenceLaw f W N ref s) p g1 +
            lpNorm (referenceLaw f W N ref s) p g2) := h12b
    have hrewrite : (fun Z : Config N => |g1 Z| + |g2 Z| + |g3 Z|) =
        fun Z : Config N => (|g1 Z| + |g2 Z|) + |g3 Z| := by
      funext Z; ring
    calc lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g1 Z| + |g2 Z| + |g3 Z|)
        = lpNorm (referenceLaw f W N ref s) p
            (fun Z : Config N => (|g1 Z| + |g2 Z|) + |g3 Z|) := by rw [hrewrite]
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) *
          (lpNorm (referenceLaw f W N ref s) p (fun Z : Config N => |g1 Z| + |g2 Z|) +
            lpNorm (referenceLaw f W N ref s) p g3) := hstep
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) *
          ((2 : ℝ) ^ ((1 : ℝ) / 3) *
            (lpNorm (referenceLaw f W N ref s) p g1 +
              lpNorm (referenceLaw f W N ref s) p g2) +
            lpNorm (referenceLaw f W N ref s) p g3) := by
          gcongr
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) *
            (lpNorm (referenceLaw f W N ref s) p g1 +
              lpNorm (referenceLaw f W N ref s) p g2) +
          (2 : ℝ) ^ ((1 : ℝ) / 3) * lpNorm (referenceLaw f W N ref s) p g3 := by
          have h23 : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) =
              (2 : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; norm_num
          rw [← h23]
          ring
  have hrate_nonneg : 0 ≤ A * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
      (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    positivity
  have hpos1 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
  have hcomb_bound : lpNorm (referenceLaw f W N ref s) p
      (fun Z : Config N => |g1 Z| + |g2 Z| + |g3 Z|) ≤
      Cfin * A * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) := by
    refine hlp_sum_le.trans ?_
    have hpos23 : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    have ha1 := mul_le_mul_of_nonneg_left hg1_lp hpos23
    have ha2 := mul_le_mul_of_nonneg_left hg2_lp hpos23
    have ha3 := mul_le_mul_of_nonneg_left hg3_lp hpos1
    have hsum := add_le_add (add_le_add ha1 ha2) ha3
    have hLform : (2 : ℝ) ^ ((2 : ℝ) / 3) *
          (lpNorm (referenceLaw f W N ref s) p g1 +
            lpNorm (referenceLaw f W N ref s) p g2) +
        (2 : ℝ) ^ ((1 : ℝ) / 3) * lpNorm (referenceLaw f W N ref s) p g3 =
        (2 : ℝ) ^ ((2 : ℝ) / 3) * lpNorm (referenceLaw f W N ref s) p g1 +
        (2 : ℝ) ^ ((2 : ℝ) / 3) * lpNorm (referenceLaw f W N ref s) p g2 +
        (2 : ℝ) ^ ((1 : ℝ) / 3) * lpNorm (referenceLaw f W N ref s) p g3 := by ring
    rw [hLform]
    refine hsum.trans ?_
    dsimp [Cfin]
    apply le_of_eq
    ring
  constructor
  · exact htrun_int
  · have hfinal := hlp_trun_le.trans hcomb_bound
    have hlp_eq : RieszChaos.M15.lpNorm (referenceLaw f W N ref s) p
        (truncatedTransportFormula (N := N) f Φ a s) =
        configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
          (truncatedTransportFormula (N := N) f Φ a s) := by
      unfold RieszChaos.M15.lpNorm configLpNorm
      dsimp [p]
    rw [← hlp_eq]
    simpa [A] using hfinal

end

end RieszChaos.ProofsB
