module

public import RieszChaos.ProofsB.ExactCoulombIdentityReduction
public import RieszChaos.ProofsB.M2TruncatedQuadraticAvg
public import RieszChaos.ProofsB.M3SoftCentring
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Variance identity for a normalised sum of i.i.d. centred bounded random
variables on a product measure. -/
lemma integral_sq_sum_iid {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) {a : Phase → ℝ} (ha_meas : Measurable a)
    {B : ℝ} (hB0 : 0 ≤ B) (ha_bdd : ∀ z : Phase, |a z| ≤ B)
    (ha_mean : ∫ z : Phase, a z ∂μ = 0) :
    ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) =
      (N : ℝ)⁻¹ * ∫ z : Phase, a z ^ 2 ∂μ := by
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have hμN : Measure.pi (fun _ : Fin N => μ) = Measure.pi fun _ : Fin N => μ := rfl
  have hmem : MemLp a 2 μ :=
    MemLp.of_bound ha_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact ha_bdd z)
  have hvar_a : ProbabilityTheory.variance a μ = ∫ z : Phase, a z ^ 2 ∂μ :=
    ProbabilityTheory.variance_of_integral_eq_zero ha_meas.aemeasurable ha_mean
  have hsumvar := ProbabilityTheory.variance_sum_pi (ι := Fin N)
    (Ω := fun _ : Fin N => Phase) (μ := fun _ : Fin N => μ)
    (X := fun _ : Fin N => a) (fun _ => hmem)
  have hfun_eq : (∑ i : Fin N, fun ω : Config N => a (ω i)) =
      (fun Z : Config N => ∑ i : Fin N, a (Z i)) := by
    funext Z
    simp [Finset.sum_apply]
  have hsumvar' : ProbabilityTheory.variance (fun Z : Config N =>
        ∑ i : Fin N, a (Z i)) (Measure.pi fun _ : Fin N => μ) =
      (N : ℝ) * ProbabilityTheory.variance a μ := by
    rw [← hfun_eq, hsumvar]
    have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
    calc ∑ i : Fin N, ProbabilityTheory.variance a μ
        = (Finset.univ : Finset (Fin N)).card • ProbabilityTheory.variance a μ :=
            Finset.sum_const _
      _ = (N : ℝ) * ProbabilityTheory.variance a μ := by
            rw [hcard, nsmul_eq_mul]
  have hint_eval : ∀ i : Fin N,
      ∫ Z : Config N, a (Z i) ∂(Measure.pi fun _ : Fin N => μ) =
        ∫ z : Phase, a z ∂μ := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin N => μ) i
    have hint : Integrable a μ := hmem.integrable one_le_two
    calc ∫ Z : Config N, a (Z i) ∂(Measure.pi fun _ : Fin N => μ)
        = ∫ z : Phase, a z
            ∂(Measure.map (fun Z : Config N => Z i)
              (Measure.pi fun _ : Fin N => μ)) := by
          refine (integral_map (measurable_pi_apply i).aemeasurable ?_).symm
          rw [hmp.map_eq]
          exact hmem.aestronglyMeasurable
      _ = ∫ z : Phase, a z ∂μ := by rw [hmp.map_eq]
  have hmeas_eval : ∀ i : Fin N,
      Measurable (fun Z : Config N => a (Z i)) := fun i =>
    ha_meas.comp (measurable_pi_apply i)
  have hint_eval_int : ∀ i : Fin N,
      Integrable (fun Z : Config N => a (Z i))
        (Measure.pi fun _ : Fin N => μ) := fun i =>
    (MemLp.of_bound (hmeas_eval i).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs]; exact ha_bdd (Z i))).integrable one_le_two
  have hSmeas : AEMeasurable (fun Z : Config N => ∑ i : Fin N, a (Z i))
      (Measure.pi fun _ : Fin N => μ) :=
    (Finset.measurable_sum Finset.univ
      (fun i _ => hmeas_eval i)).aemeasurable
  have hmean_sum : ∫ Z : Config N, (∑ i : Fin N, a (Z i))
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hint_eval_int i)]
    simp_rw [hint_eval]
    simp [ha_mean]
  have hvar_sum : ProbabilityTheory.variance (fun Z : Config N =>
        ∑ i : Fin N, a (Z i)) (Measure.pi fun _ : Fin N => μ) =
      ∫ Z : Config N, (∑ i : Fin N, a (Z i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) :=
    ProbabilityTheory.variance_of_integral_eq_zero hSmeas hmean_sum
  have hSsq_int : Integrable (fun Z : Config N => (∑ i : Fin N, a (Z i)) ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ (fun i _ => hmeas_eval i)).pow_const 2).aestronglyMeasurable
      (((N : ℝ) * B) ^ 2) (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hsum_le : |∑ i : Fin N, a (Z i)| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, a (Z i)| ≤ ∑ i : Fin N, |a (Z i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ => ha_bdd (Z i)
        _ = (N : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
      = (N : ℝ)⁻¹ ^ 2 * ∫ Z : Config N, (∑ i : Fin N, a (Z i)) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [← integral_const_mul]
        congr 1
        funext Z
        ring
    _ = (N : ℝ)⁻¹ ^ 2 *
          ((N : ℝ) * ∫ z : Phase, a z ^ 2 ∂μ) := by
        rw [← hvar_sum, hsumvar', hvar_a]
    _ = (N : ℝ)⁻¹ * ∫ z : Phase, a z ^ 2 ∂μ := by
        field_simp

/-- `L¹(G_s)` bound for the exact-Coulomb one-particle score-field term,
uniformly in `s ∈ [0,T]`, of order `N^{-1/2}`. -/
theorem exactCoulomb_oneParticleL1Bound_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (_hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombOneParticleL1Bound D T := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨BE, hBE0, hEb⟩ := soft_rieszField_bound hf
  refine ⟨Bψ * BE, mul_nonneg hBψ0 hBE0, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  intro s hs
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  haveI hprobG : IsProbabilityMeasure (productLaw f s N) :=
    smb_SoftProfileCoulomb_isProbabilityMeasure_productLaw hf hT0 hsT0 N
  let a : Phase → ℝ := fun z =>
    inner ℝ (velocityScore f s z) (rieszField 2 f s (position z))
  have hψcont : Continuous (fun z : Phase => velocityScore f s z) := by
    have hjoint := soft_velocityScore_continuousOn hf hT0
    have hmap : Continuous (fun z : Phase => (s, z)) := continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hjoint.comp hmap.continuousOn (fun z _ => ⟨hsT0, mem_univ _⟩))
  have hEcont : Continuous (fun z : Phase => rieszField 2 f s (position z)) := by
    have hjoint := soft_rieszField_continuousOn hf
    have hpos : Continuous (fun z : Phase => position z) := continuous_fst
    have hmap : Continuous (fun z : Phase => (s, position z)) :=
      continuous_const.prodMk hpos
    exact continuousOn_univ.mp (hjoint.comp hmap.continuousOn (fun z _ => ⟨hsT0, mem_univ _⟩))
  have hXcont : Continuous a := hψcont.inner hEcont
  have ha_meas : Measurable a := hXcont.measurable
  have ha_bdd : ∀ z : Phase, |a z| ≤ Bψ * BE := by
    intro z
    calc |a z| = |inner ℝ (velocityScore f s z)
          (rieszField 2 f s (position z))| := rfl
      _ ≤ ‖velocityScore f s z‖ * ‖rieszField 2 f s (position z)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ Bψ * BE :=
            mul_le_mul (hψb s hsT0 z) (hEb s hsT0 _) (norm_nonneg _) hBψ0
  -- Mean zero by velocity integration by parts.
  have hGint : Integrable (fun x : Pos =>
      ‖rieszField 2 f s x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) volume := by
    have hbase : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    refine (hbase.const_mul BE).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((soft_rieszField_measurable hf hsT0).norm.mul
        ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by positivity) _))]
      exact mul_le_mul_of_nonneg_right (hEb s hsT0 x)
        (Real.rpow_nonneg (by positivity) _)
  have ha_mean : ∫ z : Phase, a z ∂(vlasovMeasure f s) = 0 :=
    ecm1_velocity_centring hf hsT0 (soft_rieszField_measurable hf hsT0) hGint
  -- Second moment of the one-particle term.
  have hsq_eq := integral_sq_sum_iid (μ := vlasovMeasure f s) hN1 ha_meas
    (mul_nonneg hBψ0 hBE0) ha_bdd ha_mean
  have hpl : productLaw f s N = Measure.pi fun _ : Fin N => vlasovMeasure f s := rfl
  have hsq_eq' : ∫ Z : Config N,
        (exactCoulombOneParticleTerm D N s Z) ^ 2 ∂(productLaw f s N) =
      (N : ℝ)⁻¹ * ∫ z : Phase, (a z) ^ 2 ∂(vlasovMeasure f s) := by
    rw [hpl]
    simpa [exactCoulombOneParticleTerm, a] using hsq_eq
  have hX2_le : ∫ z : Phase, (a z) ^ 2 ∂(vlasovMeasure f s) ≤ (Bψ * BE) ^ 2 := by
    have hintX2 : Integrable (fun z : Phase => (a z) ^ 2) (vlasovMeasure f s) := by
      refine Integrable.of_bound (ha_meas.pow_const 2).aestronglyMeasurable
        ((Bψ * BE) ^ 2) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a z)) (ha_bdd z) 2
    have hconst : Integrable (fun _ : Phase => (Bψ * BE) ^ 2) (vlasovMeasure f s) :=
      integrable_const _
    calc ∫ z : Phase, (a z) ^ 2 ∂(vlasovMeasure f s)
        ≤ ∫ _z : Phase, (Bψ * BE) ^ 2 ∂(vlasovMeasure f s) := by
          refine integral_mono hintX2 hconst fun z => ?_
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a z)) (ha_bdd z) 2
      _ = (Bψ * BE) ^ 2 := by
          rw [integral_const, Measure.real_def, measure_univ]
          simp
  have hterm_sq_le : ∫ Z : Config N,
        (exactCoulombOneParticleTerm D N s Z) ^ 2 ∂(productLaw f s N) ≤
      (Bψ * BE / Real.sqrt (N : ℝ)) ^ 2 := by
    rw [hsq_eq']
    have hC0 : 0 ≤ Bψ * BE := mul_nonneg hBψ0 hBE0
    calc (N : ℝ)⁻¹ * ∫ z : Phase, (a z) ^ 2 ∂(vlasovMeasure f s)
        ≤ (N : ℝ)⁻¹ * (Bψ * BE) ^ 2 :=
          mul_le_mul_of_nonneg_left hX2_le (by positivity)
      _ = (Bψ * BE / Real.sqrt (N : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          field_simp
  -- L¹ bound via Cauchy-Schwarz.
  have hterm_cont : Continuous (fun Z : Config N =>
      exactCoulombOneParticleTerm D N s Z) := by
    have hsum : Continuous (fun Z : Config N => ∑ i : Fin N, a (Z i)) := by
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact hXcont.comp (continuous_apply i)
    exact continuous_const.mul hsum
  have hterm_meas : Measurable (fun Z : Config N =>
      exactCoulombOneParticleTerm D N s Z) := hterm_cont.measurable
  have hsqi : Integrable (fun Z : Config N =>
      (exactCoulombOneParticleTerm D N s Z) ^ 2) (productLaw f s N) := by
    refine Integrable.of_bound (hterm_meas.pow_const 2).aestronglyMeasurable
      ((Bψ * BE) ^ 2) (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hterm_bdd : |exactCoulombOneParticleTerm D N s Z| ≤ Bψ * BE := by
      unfold exactCoulombOneParticleTerm
      have hsum_le : |∑ i : Fin N, a (Z i)| ≤ (N : ℝ) * (Bψ * BE) := by
        calc |∑ i : Fin N, a (Z i)| ≤ ∑ i : Fin N, |a (Z i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, Bψ * BE := Finset.sum_le_sum fun i _ => ha_bdd (Z i)
          _ = (N : ℝ) * (Bψ * BE) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
      calc |(N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)|
          = (N : ℝ)⁻¹ * |∑ i : Fin N, a (Z i)| := by
            rw [abs_mul, abs_of_nonneg hNinv0]
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Bψ * BE)) :=
            mul_le_mul_of_nonneg_left hsum_le hNinv0
        _ = Bψ * BE := by field_simp
    exact pow_le_pow_left₀ (abs_nonneg _) hterm_bdd 2
  have hL1 := lintegral_abs_le_sqrt_sq (μ := productLaw f s N)
    (g := fun Z : Config N => exactCoulombOneParticleTerm D N s Z)
    hterm_meas.aemeasurable
  have hsqlin := smb_lintegral_ofReal_sq_eq_ofReal_integral_sq (μ := productLaw f s N)
    (g := fun Z : Config N => exactCoulombOneParticleTerm D N s Z) hsqi
  have hnn : 0 ≤ ∫ Z : Config N,
      (exactCoulombOneParticleTerm D N s Z) ^ 2 ∂(productLaw f s N) :=
    integral_nonneg fun Z => sq_nonneg _
  calc (∫⁻ Z : Config N,
        ENNReal.ofReal |exactCoulombOneParticleTerm D N s Z|
        ∂(productLaw f s N))
      ≤ (∫⁻ Z : Config N,
          ENNReal.ofReal ((exactCoulombOneParticleTerm D N s Z) ^ 2)
          ∂(productLaw f s N)) ^ (1 / 2 : ℝ) := hL1
    _ = (ENNReal.ofReal (∫ Z : Config N,
          (exactCoulombOneParticleTerm D N s Z) ^ 2
          ∂(productLaw f s N))) ^ (1 / 2 : ℝ) := by rw [hsqlin]
    _ = ENNReal.ofReal ((∫ Z : Config N,
          (exactCoulombOneParticleTerm D N s Z) ^ 2
          ∂(productLaw f s N)) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
    _ ≤ ENNReal.ofReal (Bψ * BE / Real.sqrt (N : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_eq_rpow]
        refine (Real.sqrt_le_sqrt hterm_sq_le).trans_eq ?_
        rw [Real.sqrt_sq (div_nonneg (mul_nonneg hBψ0 hBE0) (Real.sqrt_nonneg _))]

end RieszChaos.ProofsB
