module

public import RieszChaos.ProofsB.Sign.SignInitialBounds
public import RieszChaos.ProofsB.SoftMeasureBochner

/-!
# The initial-time single-pair estimate (`r = 1`, pair block, `u = 0`)

This module combines the zero-offset integration-by-parts identity
`initial_pair_ibp_identity` with the spatial kernel bound
`inner_potential_kernel_bound` to prove the `r = 1`, `u = 0` pair-block case of
the absolute-value estimate of the frozen `lemma_sign` statement.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

/-- Uniform bound of the zero-offset pair integrand. -/
lemma abs_initialPairL_le {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → Phase → ℝ} {s : ℝ} {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
    (hscore : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Cψ) (z z' : Phase) :
    |initialPairL α χ row N f s z z'| ≤ 2 * Cψ * (signA row N) ^ (-α) := by
  unfold initialPairL
  have hdiff : ‖velocityScore f s z - velocityScore f s z'‖ ≤ 2 * Cψ := by
    calc ‖velocityScore f s z - velocityScore f s z'‖
        ≤ ‖velocityScore f s z‖ + ‖velocityScore f s z'‖ := norm_sub_le _ _
      _ ≤ Cψ + Cψ := add_le_add (hscore z) (hscore z')
      _ = 2 * Cψ := by ring
  have hF := norm_predictionForce_le hα hχ hrow hN (position z - position z')
  have hApos : 0 < signA row N := signA_pos row hN
  have hApow_nonneg : 0 ≤ (signA row N) ^ (-α) :=
    le_of_lt (Real.rpow_pos_of_pos hApos _)
  have hval :
      |⟪velocityScore f s z - velocityScore f s z',
          predictionForce α χ row N (position z - position z')⟫_ℝ| ≤
        2 * Cψ * (signA row N) ^ (-α) := by
    calc
      |⟪velocityScore f s z - velocityScore f s z',
          predictionForce α χ row N (position z - position z')⟫_ℝ|
          ≤ ‖velocityScore f s z - velocityScore f s z'‖ *
              ‖predictionForce α χ row N (position z - position z')‖ :=
              abs_real_inner_le_norm _ _
      _ ≤ (2 * Cψ) * (signA row N) ^ (-α) :=
              mul_le_mul hdiff hF (norm_nonneg _) (by positivity)
  have hcut : |1 - χ (‖velocity z - velocity z'‖ / signW row N)| ≤ 1 := by
    have hw : 0 < signW row N := signW_pos row hN
    have hb := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg (velocity z - velocity z')) hw.le)
    exact abs_le.mpr ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have hmul := mul_le_mul hval hcut (abs_nonneg _)
    (mul_nonneg (by positivity) hApow_nonneg)
  calc
    |⟪velocityScore f s z - velocityScore f s z',
        predictionForce α χ row N (position z - position z')⟫_ℝ *
        (1 - χ (‖velocity z - velocity z'‖ / signW row N))|
        = |⟪velocityScore f s z - velocityScore f s z',
            predictionForce α χ row N (position z - position z')⟫_ℝ| *
            |1 - χ (‖velocity z - velocity z'‖ / signW row N)| := by
              rw [abs_mul]
    _ ≤ (2 * Cψ * (signA row N) ^ (-α)) * 1 := hmul
    _ = 2 * Cψ * (signA row N) ^ (-α) := mul_one _

/-- The one-particle density measure of a strong profile is a probability
measure, derived from the Vlasov frame existence theorem. -/
lemma isProbabilityMeasure_oneParticleMeasure_of_strongProfile {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (oneParticleMeasure (f s)) := by
  obtain ⟨Φ, hframe⟩ := RieszChaos.Proofs.exists_vlasovFrame_proof (α := α) (T := T)
    (f := f) hf.toBaseProfile.toC2 hα
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hs
  simpa [vlasovMeasure, oneParticleMeasure] using hprob

/-- Mass one of the strong profile, integrated against Lebesgue measure. -/
lemma integral_abs_f_eq_one_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∫ z : Phase, |f s z| ∂volume = 1 := by
  haveI hprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_strongProfile hα hf hs
  have hint : Integrable (f s) (volume : Measure Phase) :=
    hf.toBaseProfile.classical.integrable s hs
  have hnn : ∀ z : Phase, 0 ≤ f s z := fun z => (hf.toBaseProfile.toC2.positive s hs z).le
  have h1 : oneParticleMeasure (f s) Set.univ = ENNReal.ofReal (∫ z : Phase, f s z) :=
    oneParticleMeasure_univ_of_integral hint hnn
  have h2 : oneParticleMeasure (f s) Set.univ = 1 := hprob.measure_univ
  have hmass : ∫ z : Phase, f s z = 1 := ENNReal.ofReal_eq_one.mp (h1 ▸ h2)
  have heq : (fun z : Phase => |f s z|) = fun z : Phase => f s z := by
    funext z
    exact abs_of_pos (hf.toBaseProfile.toC2.positive s hs z)
  rw [heq, hmass]

/-- Reduction of a pair-observable integral under the product law to a double
Lebesgue integral weighted by the one-particle density. -/
lemma integral_pair_productLaw {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} (hij : i ≠ j) {P : Phase → Phase → ℝ}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    ∫ Z : Config N, P (Z i) (Z j) ∂(productLaw f s N) =
      ∫ z : Phase, ∫ z' : Phase, f s z * f s z' * P z z' ∂volume ∂volume := by
  haveI hμ : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_strongProfile hα hf hs
  have h1 : ∫ Z : Config N, P (Z i) (Z j) ∂(productLaw f s N) =
      ∫ z : Phase, ∫ z' : Phase, P z z'
        ∂(oneParticleMeasure (f s)) ∂(oneParticleMeasure (f s)) := by
    simpa [productLaw, productMeasure] using
      RieszChaos.ProofsB.smb_integral_pair_eval_of_ne
        (μ := oneParticleMeasure (f s)) hP_meas hP_bdd hij
  rw [h1]
  have hinner : ∀ z : Phase, (∫ z' : Phase, P z z' ∂(oneParticleMeasure (f s))) =
      ∫ z' : Phase, f s z' * P z z' ∂volume := by
    intro z
    have h := RieszChaos.ProofsB.densityPackage_vlasov_integral (α := α) (T := T)
      (f := f) hf.toBaseProfile.toC2 hs (fun z' : Phase => P z z')
    simpa [vlasovMeasure, oneParticleMeasure, smul_eq_mul] using h
  have hout : (∫ z : Phase, (∫ z' : Phase, P z z' ∂(oneParticleMeasure (f s)))
        ∂(oneParticleMeasure (f s))) =
      ∫ z : Phase, f s z * (∫ z' : Phase, f s z' * P z z' ∂volume) ∂volume := by
    have h := RieszChaos.ProofsB.densityPackage_vlasov_integral (α := α) (T := T)
      (f := f) hf.toBaseProfile.toC2 hs
      (fun z : Phase => ∫ z' : Phase, f s z' * P z z' ∂volume)
    have hcongr : (∫ z : Phase, (∫ z' : Phase, P z z'
          ∂(oneParticleMeasure (f s))) ∂(oneParticleMeasure (f s))) =
        ∫ z : Phase, (∫ z' : Phase, f s z' * P z z' ∂volume)
          ∂(oneParticleMeasure (f s)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hinner
    rw [hcongr]
    simpa [vlasovMeasure, oneParticleMeasure, smul_eq_mul] using h
  rw [hout]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change f s z * (∫ z' : Phase, f s z' * P z z' ∂volume) =
      ∫ z' : Phase, f s z * f s z' * P z z' ∂volume
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z' => by ring

/-- Uniform velocity-slice `L¹` bound for `|f_t|`. -/
lemma exists_vel_integral_abs_f_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) :
    ∃ Mρ : ℝ, 0 ≤ Mρ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫ v : Pos, |f t (x, v)| ∂volume ≤ Mρ := by
  let hC2 := hf.toBaseProfile.toC2
  obtain ⟨M, hM0, hM⟩ := RieszChaos.ProofsB.densityPackage_spatialDensity_uniform_bound hC2
  refine ⟨M, hM0, fun t ht x => ?_⟩
  have hpos : ∀ v : Pos, 0 < f t (x, v) := fun v => hC2.positive t ht (x, v)
  have heq : (fun v : Pos => |f t (x, v)|) = fun v : Pos => f t (x, v) := by
    funext v
    exact abs_of_pos (hpos v)
  rw [heq]
  have hρ : spatialDensity f t x = ∫ v : Pos, f t (x, v) ∂volume := rfl
  have hnn : 0 ≤ ∫ v : Pos, f t (x, v) ∂volume :=
    integral_nonneg (fun v => (hpos v).le)
  rw [← hρ]
  exact (abs_le.mp (hM t ht x)).2

/-- Uniform velocity-slice bound for `‖fderiv f_t‖`. -/
lemma exists_vel_integral_norm_fderiv_f_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) :
    ∃ Md : ℝ, 0 ≤ Md ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫ v : Pos, ‖fderiv ℝ (f t) (x, v)‖ ∂volume ≤ Md := by
  let hC2 := hf.toBaseProfile.toC2
  obtain ⟨C, hC0, hC⟩ := RieszChaos.ProofsB.densityPackage_f_fderiv_bound hC2
  have hint2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hI2_nonneg : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume :=
    integral_nonneg (fun v => by positivity)
  refine ⟨C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume),
    mul_nonneg hC0 hI2_nonneg, fun t ht x => ?_⟩
  have hmaj : Integrable (fun v : Pos => C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume :=
    hint2.const_mul C
  have hmeas : AEStronglyMeasurable (fun v : Pos =>
      ‖fderiv ℝ (f t) (x, v)‖) volume := by
    have hC1 : ContDiff ℝ 1 (fderiv ℝ (f t)) :=
      hC2.contDiff_two t ht |>.fderiv_right (m := 1) (by norm_num)
    have hcont : Continuous (fun v : Pos => ‖fderiv ℝ (f t) (x, v)‖) := by
      have hm : Continuous (fun v : Pos => (x, v)) := continuous_const.prodMk continuous_id
      exact (hC1.continuous.comp hm).norm
    exact hcont.aestronglyMeasurable
  have hbound : ∀ v : Pos, ‖fderiv ℝ (f t) (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    have h := hC t ht (x, v)
    have hbase : 1 ≤ 1 + phaseNormSq ((x, v) : Phase) := by
      linarith [phaseNormSq_nonneg ((x, v) : Phase)]
    have h5 : (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) ≤
        (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
    have h4 := RieszChaos.ProofsB.one_add_phaseNormSq_rpow_neg_four_le x v
    have hxle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have hxbase : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos hxbase (by norm_num)
    calc ‖fderiv ℝ (f t) (x, v)‖
        ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h
      _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_left h5 hC0
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 hC0
      _ ≤ C * (1 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          exact mul_le_mul_of_nonneg_right hxle (by positivity)
      _ = C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hint_slice : Integrable (fun v : Pos => ‖fderiv ℝ (f t) (x, v)‖) volume :=
    hmaj.mono' hmeas (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbound v)
  calc ∫ v : Pos, ‖fderiv ℝ (f t) (x, v)‖ ∂volume
      ≤ ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume :=
        integral_mono hint_slice hmaj hbound
    _ = C * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂volume) := by
        rw [integral_const_mul]


/-- Comparison of the potential `L¹` scale with the frozen `lemma_sign`
factor: `R_*^{4-α} ≤ R_*^{2+d}/h` whenever `d ≤ 2 - α`. -/
lemma signRstar_rpow_le {α : ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) :
    (signRstar row N) ^ (4 - α) ≤
      signRstar row N ^ (2 + (row.d : ℝ)) / signH row N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_trans zero_le_one hN1
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hHpos : 0 < signH row N := signH_pos row hN
  rw [le_div_iff₀ hHpos]
  rcases hrow with rfl | rfl
  · have hz : 0 < (scalesRowSubcritical.Rstar : ℝ) := by norm_num [scalesRowSubcritical]
    have hx : 0 < (scalesRowSubcritical.h : ℝ) := by norm_num [scalesRowSubcritical]
    have hαd : α + (scalesRowSubcritical.d : ℝ) - 2 ≤ 0 := by
      have := hd; norm_num [scalesRowSubcritical] at this; linarith
    have hexp : (-(scalesRowSubcritical.Rstar : ℝ)) * (4 - α) +
        (-(scalesRowSubcritical.h : ℝ)) ≤
        (-(scalesRowSubcritical.Rstar : ℝ)) * (2 + (scalesRowSubcritical.d : ℝ)) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hαd]
    unfold signRstar signH lengthScale
    rw [← Real.rpow_mul hN0 (x := (N : ℝ)), ← Real.rpow_mul hN0 (x := (N : ℝ))]
    rw [← Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (by omega : N ≠ 0)) ]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hexp
  · have hz : 0 < (scalesRowCoulomb.Rstar : ℝ) := by norm_num [scalesRowCoulomb]
    have hx : 0 < (scalesRowCoulomb.h : ℝ) := by norm_num [scalesRowCoulomb]
    have hαd : α + (scalesRowCoulomb.d : ℝ) - 2 ≤ 0 := by
      have := hd; norm_num [scalesRowCoulomb] at this; linarith
    have hexp : (-(scalesRowCoulomb.Rstar : ℝ)) * (4 - α) +
        (-(scalesRowCoulomb.h : ℝ)) ≤
        (-(scalesRowCoulomb.Rstar : ℝ)) * (2 + (scalesRowCoulomb.d : ℝ)) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hαd]
    unfold signRstar signH lengthScale
    rw [← Real.rpow_mul hN0 (x := (N : ℝ)), ← Real.rpow_mul hN0 (x := (N : ℝ))]
    rw [← Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (by omega : N ≠ 0))]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hexp

/-- Pointwise bound of the integrated zero-offset pair product using the
integration-by-parts identity and the spatial potential kernel bound. -/
lemma abs_initial_pair_integral_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ} (hN : 1 ≤ N)
    {Cψ Cψ' Mρ Md : ℝ} (hCψ0 : 0 ≤ Cψ) (hCψ'0 : 0 ≤ Cψ')
    (hψ : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Cψ)
    (hψ' : ∀ (k : Fin 3) (z : Phase),
      ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) z‖ ≤ Cψ')
    (hMρ : ∀ x : Pos, ∫ v : Pos, |f s (x, v)| ∂volume ≤ Mρ)
    (hMd : ∀ x : Pos, ∫ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ∂volume ≤ Md)
    (zi : Phase) :
    |∫ z' : Phase, f s zi * f s z' * initialPairL α χ row N f s zi z' ∂volume|
      ≤ 3 * |f s zi| * (Cψ' * Mρ + 2 * Cψ * Md) *
          (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
  have hα1 : 0 < α - 1 := by linarith [hα.1]
  have hApos : 0 < signA row N := signA_pos row hN
  let V : Pos → ℝ := fun Y => predictionPotential α χ row N Y
  let W : Phase → ℝ := fun z => V (position zi - position z)
  let G : Phase → ℝ := fun z => Cψ' * |f s z| + 2 * Cψ * ‖fderiv ℝ (f s) z‖
  let Tk : Fin 3 → Phase → ℝ := fun k z =>
    fderiv ℝ (fun z' : Phase => initialScalarField α χ row N f s zi k z') z
      (phaseDirection k)
  -- Integrability of the density terms
  have hfint : Integrable (fun z : Phase => |f s z|) volume := by
    have h := (hf.toBaseProfile.classical).integrable s hs
    simpa [Real.norm_eq_abs] using h.norm
  have hfderivint : Integrable (fun z : Phase => ‖fderiv ℝ (f s) z‖) volume :=
    integrable_norm_fderiv_f_of_strongProfile hf hs
  have hGint : Integrable G volume := by
    have h1 : Integrable (fun z : Phase => Cψ' * |f s z|) volume := hfint.const_mul Cψ'
    have h2 : Integrable (fun z : Phase => (2 * Cψ) * ‖fderiv ℝ (f s) z‖) volume :=
      hfderivint.const_mul (2 * Cψ)
    have hsum := h1.add h2
    convert hsum using 1
  have hWabs : ∀ z : Phase, |W z| ≤ 4 * ((signA row N) ^ (1 - α) / (α - 1)) := by
    intro z
    have hnn : 0 ≤ W z := predictionPotential_nonneg hχ hrow hN _
    rw [abs_of_nonneg hnn]
    exact predictionPotential_le_const hα hχ hrow hN _
  let C0 : ℝ := 4 * ((signA row N) ^ (1 - α) / (α - 1))
  have hC0_nonneg : 0 ≤ C0 := by
    have hpow : 0 ≤ (signA row N) ^ (1 - α) := Real.rpow_nonneg hApos.le _
    exact mul_nonneg (by norm_num) (div_nonneg hpow hα1.le)
  have hWcont : Continuous W :=
    continuous_predictionPotential_comp_sub (α := α) hα hχ hrow hN zi
  have hFint : Integrable (fun z : Phase => G z * |W z|) volume := by
    have hmeas : AEStronglyMeasurable (fun z : Phase => G z * |W z|) volume := by
      have hfc : Continuous (fun z : Phase => f s z) :=
        (hf.toBaseProfile.toC2.contDiff_two s hs).continuous
      have hfd : Continuous (fun z : Phase => fderiv ℝ (f s) z) := by
        have hC1 : ContDiff ℝ 1 (fderiv ℝ (f s)) :=
          (hf.toBaseProfile.toC2.contDiff_two s hs).fderiv_right (m := 1) (by norm_num)
        exact hC1.continuous
      have hGcont : Continuous G :=
        (continuous_const.mul hfc.abs).add (continuous_const.mul hfd.norm)
      exact (hGcont.mul hWcont.abs).measurable.aestronglyMeasurable
    refine (hGint.const_mul C0).mono' hmeas
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hGnn : 0 ≤ G z := by
      have := hGint
      exact add_nonneg (mul_nonneg hCψ'0 (abs_nonneg _))
        (mul_nonneg (by positivity) (norm_nonneg _))
    rw [abs_of_nonneg hGnn]
    calc G z * |W z| ≤ G z * C0 := mul_le_mul_of_nonneg_left (hWabs z) hGnn
      _ = C0 * G z := by ring
  -- integrability of each W * Tk
  have hTk_meas : ∀ k : Fin 3, Measurable (fun z : Phase => Tk k z) := by
    intro k
    exact measurable_fderiv_apply_const ℝ
      (f := fun z : Phase => initialScalarField α χ row N f s zi k z) (phaseDirection k)
  have hWT_int : ∀ k : Fin 3, Integrable (fun z : Phase => W z * Tk k z) volume := by
    intro k
    have hmeas : AEStronglyMeasurable (fun z : Phase => W z * Tk k z) volume :=
      (hWcont.measurable.mul (hTk_meas k)).aestronglyMeasurable
    have hmaj : Integrable (fun z : Phase => |f s zi| * (G z * |W z|)) volume :=
      hFint.const_mul |f s zi|
    refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hdT := norm_fderiv_initialScalarField_phaseDirection_le hf hs hχ row hN zi k z
      (Cψ := Cψ) (Cψ' := Cψ') hψ (hψ' k)
    have h1 : |W z| * |Tk k z| ≤ |W z| * (|f s zi| * G z) :=
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs, Tk] using hdT) (abs_nonneg _)
    calc |W z| * |Tk k z|
        ≤ |W z| * (|f s zi| * G z) := h1
      _ = |f s zi| * (G z * |W z|) := by ring
  -- kernel bound for each summand
  have hker := inner_potential_kernel_bound (α := α) (χ := χ) (row := row) hα hχ hrow
    hN hf hs hCψ0 hCψ'0 hMρ hMd (position zi)
  have hWT_le : ∀ k : Fin 3,
      ∫ z' : Phase, |W z' * Tk k z'| ∂volume ≤
        |f s zi| * (Cψ' * Mρ + 2 * Cψ * Md) *
          (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
    intro k
    have hmono : (∫ z' : Phase, |W z' * Tk k z'| ∂volume) ≤
        ∫ z' : Phase, |f s zi| * (G z' * |W z'|) ∂volume := by
      refine integral_mono (hWT_int k).norm (hFint.const_mul |f s zi|) ?_
      intro z
      have hdT := norm_fderiv_initialScalarField_phaseDirection_le hf hs hχ row hN zi k z
        (Cψ := Cψ) (Cψ' := Cψ') hψ (hψ' k)
      have hGnn : 0 ≤ G z := add_nonneg (mul_nonneg hCψ'0 (abs_nonneg _))
        (mul_nonneg (by positivity) (norm_nonneg _))
      have h1 : |W z| * |Tk k z| ≤ |W z| * (|f s zi| * G z) :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs, Tk] using hdT) (abs_nonneg _)
      calc |W z * Tk k z| = |W z| * |Tk k z| := by rw [abs_mul]
        _ ≤ |W z| * (|f s zi| * G z) := h1
        _ = |f s zi| * (G z * |W z|) := by ring
    have hker' : (∫ z' : Phase, G z' * |W z'| ∂volume) ≤
        (Cψ' * Mρ + 2 * Cψ * Md) *
          (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
      simpa [G, W, V] using hker
    calc (∫ z' : Phase, |W z' * Tk k z'| ∂volume)
        ≤ ∫ z' : Phase, |f s zi| * (G z' * |W z'|) ∂volume := hmono
      _ = |f s zi| * (∫ z' : Phase, G z' * |W z'| ∂volume) := by
          rw [integral_const_mul]
      _ ≤ |f s zi| * ((Cψ' * Mρ + 2 * Cψ * Md) *
            (∫ y : Pos, |predictionPotential α χ row N y| ∂volume)) :=
          mul_le_mul_of_nonneg_left hker' (abs_nonneg _)
      _ = |f s zi| * (Cψ' * Mρ + 2 * Cψ * Md) *
            (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by ring
  -- main chain
  have hIBP := initial_pair_ibp_identity (α := α) hα hf row hrow hχ hs N hN zi
  have hS_eq : (∫ z' : Phase, W z' * (∑ k : Fin 3, Tk k z') ∂volume) =
      ∑ k : Fin 3, ∫ z' : Phase, W z' * Tk k z' ∂volume := by
    have hfun : (fun z' : Phase => W z' * (∑ k : Fin 3, Tk k z')) =
        fun z' : Phase => ∑ k : Fin 3, W z' * Tk k z' := by
      funext z'
      rw [Finset.mul_sum]
    rw [hfun]
    exact integral_fin_sum_phase (fun k => hWT_int k)
  calc |∫ z' : Phase, f s zi * f s z' * initialPairL α χ row N f s zi z' ∂volume|
      = |∫ z' : Phase, W z' * (∑ k : Fin 3, Tk k z') ∂volume| := by
          rw [hIBP, abs_neg]
    _ = |∑ k : Fin 3, ∫ z' : Phase, W z' * Tk k z' ∂volume| := by
          rw [hS_eq]
    _ ≤ ∑ k : Fin 3, |∫ z' : Phase, W z' * Tk k z' ∂volume| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, ∫ z' : Phase, |W z' * Tk k z'| ∂volume := by
          apply Finset.sum_le_sum
          intro k _
          exact abs_integral_le_integral_abs
    _ ≤ ∑ k : Fin 3, |f s zi| * (Cψ' * Mρ + 2 * Cψ * Md) *
          (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
          apply Finset.sum_le_sum
          intro k _
          exact hWT_le k
    _ = 3 * |f s zi| * (Cψ' * Mρ + 2 * Cψ * Md) *
          (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num [nsmul_eq_mul]
          ring


/-- The `r = 1`, `u = 0`, single pair-block case of the frozen `lemma_sign`
absolute-value estimate.  All constants are uniform in the time `s`, the
flow, the update count `n`, and the pair of labels. -/
theorem lemma_sign_single_pair_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ),
        s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N) (hij : i ≠ j),
        |∫ Z : Config N,
            signProduct row χ flow n (fun _ : Fin 1 => SignBlock.pair i j hij)
              s (fun _ => (0 : ℝ)) Z ∂(productLaw f s N)| ≤
          C * (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := hf.toBaseProfile.score_boundedLipschitz.bounded
  obtain ⟨L, hL0, hL⟩ := hf.toBaseProfile.score_boundedLipschitz.lipschitz
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_vel_integral_abs_f_uniform hf
  obtain ⟨Md, hMd0, hMd⟩ := exists_vel_integral_norm_fderiv_f_uniform hf
  obtain ⟨CV, hCV0, hCV⟩ := integral_abs_predictionPotential_le (α := α) hα hχ hrow
  let Cψ' : ℝ := 2 * L
  have hCψ'0 : 0 ≤ Cψ' := by positivity
  let C : ℝ := 3 * (Cψ' * Mρ + 2 * Cψ * Md) * CV
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun N hN flow n s hs i j hij => ?_⟩
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  have hscore : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Cψ := hCψ s hsprof
  have hψvec : ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => velocityScore f s z') z‖ ≤ Cψ' := by
    intro z
    exact RieszChaos.Proofs.rk_velocityScore_fderiv_bound (hL s hsprof) hL0 z
  have hψ' : ∀ (k : Fin 3) (z : Phase),
      ‖fderiv ℝ (fun z' : Phase => (velocityScore f s z' : Fin 3 → ℝ) k) z‖ ≤ Cψ' :=
    fun k z => norm_fderiv_velocityScore_coord_le hf hsprof hψvec k z
  have hMρ_s : ∀ x : Pos, ∫ v : Pos, |f s (x, v)| ∂volume ≤ Mρ :=
    fun x => hMρ s hsprof x
  have hMd_s : ∀ x : Pos, ∫ v : Pos, ‖fderiv ℝ (f s) (x, v)‖ ∂volume ≤ Md :=
    fun x => hMd s hsprof x
  have hsign : ∀ Z : Config N,
      signProduct row χ flow n (fun _ : Fin 1 => SignBlock.pair i j hij)
        s (fun _ => (0 : ℝ)) Z =
      initialPairL α χ row N f s (Z i) (Z j) := by
    intro Z
    simp only [signProduct, Fin.prod_univ_one]
    exact signBlock_value_pair_zero (flow := flow) hsprof row (χ := χ) n i j hij Z
  have hP_meas : Measurable (Function.uncurry (initialPairL α χ row N f s)) :=
    measurable_initialPairL (α := α) (T := T) (f := f) hf hsprof hχ row hN
  have hCP0 : 0 ≤ 2 * Cψ * (signA row N) ^ (-α) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (signA_pos row hN).le _)
  have hP_bdd : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z z' : Phase, |initialPairL α χ row N f s z z'| ≤ C :=
    ⟨2 * Cψ * (signA row N) ^ (-α), hCP0,
      fun z z' => abs_initialPairL_le (f := f) (s := s) hα hχ hrow hN hCψ0 hscore z z'⟩
  have hIntEq : (∫ Z : Config N,
      signProduct row χ flow n (fun _ : Fin 1 => SignBlock.pair i j hij)
        s (fun _ => (0 : ℝ)) Z ∂(productLaw f s N)) =
      ∫ Z : Config N, initialPairL α χ row N f s (Z i) (Z j)
        ∂(productLaw f s N) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hsign
  rw [hIntEq, integral_pair_productLaw (α := α) hα hf hsprof hN hij hP_meas hP_bdd]
  -- Integrability of the double-weighted pair integrand and of its slices
  let Q : Phase → Phase → ℝ := fun z z' =>
    f s z * f s z' * initialPairL α χ row N f s z z'
  let J : Phase → ℝ := fun z => ∫ z' : Phase, Q z z' ∂volume
  have hfint : Integrable (fun z : Phase => |f s z|) volume := by
    have h := (hf.toBaseProfile.classical).integrable s hsprof
    simpa [Real.norm_eq_abs] using h.norm
  have hQ_meas : Measurable (fun q : Phase × Phase => Q q.1 q.2) := by
    have hfc : Measurable (fun z : Phase => f s z) :=
      (hf.toBaseProfile.toC2.contDiff_two s hsprof).continuous.measurable
    have h12 : Measurable (fun q : Phase × Phase => f s q.1 * f s q.2) :=
      (hfc.comp measurable_fst).mul (hfc.comp measurable_snd)
    exact h12.mul hP_meas
  obtain ⟨CP, hCP0', hCP⟩ := hP_bdd
  have hQ_int : Integrable (fun q : Phase × Phase => Q q.1 q.2)
      ((volume : Measure Phase).prod (volume : Measure Phase)) := by
    have hmaj : Integrable (fun q : Phase × Phase =>
        CP * (|f s q.1| * |f s q.2|))
        ((volume : Measure Phase).prod (volume : Measure Phase)) :=
      (hfint.mul_prod hfint).const_mul CP
    refine hmaj.mono' hQ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    have h1 : |Q q.1 q.2| = |f s q.1| * |f s q.2| *
        |initialPairL α χ row N f s q.1 q.2| := by
      simp [Q, abs_mul]
    rw [h1]
    calc |f s q.1| * |f s q.2| * |initialPairL α χ row N f s q.1 q.2|
        ≤ |f s q.1| * |f s q.2| * CP :=
          mul_le_mul_of_nonneg_left (hCP q.1 q.2)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = CP * (|f s q.1| * |f s q.2|) := by ring
  have hJ_int : Integrable J volume := by
    have h := hQ_int.integral_prod_left
    simpa [J, Q] using h
  have hJ_abs_int : Integrable (fun z : Phase => |J z|) volume := by
    simpa [Real.norm_eq_abs] using hJ_int.norm
  have hJ_bound : ∀ z : Phase, |J z| ≤
      3 * |f s z| * (Cψ' * Mρ + 2 * Cψ * Md) *
        (∫ y : Pos, |predictionPotential α χ row N y| ∂volume) := by
    intro z
    exact abs_initial_pair_integral_le (α := α) (T := T) (f := f) hα hf row hrow
      hχ hsprof hN hCψ0 hCψ'0 hscore hψ' hMρ_s hMd_s z
  let IV : ℝ := ∫ y : Pos, |predictionPotential α χ row N y| ∂volume
  let K : ℝ := 3 * (Cψ' * Mρ + 2 * Cψ * Md) * IV
  have hK_major : Integrable (fun z : Phase => K * |f s z|) volume :=
    hfint.const_mul K
  have hJ_bound' : ∀ z : Phase, |J z| ≤ K * |f s z| := by
    intro z
    have h := hJ_bound z
    calc |J z| ≤ 3 * |f s z| * (Cψ' * Mρ + 2 * Cψ * Md) * IV := by
          simpa [IV] using h
      _ = K * |f s z| := by simp [K]; ring
  have hE1 : |∫ z : Phase, J z ∂volume| ≤ ∫ z : Phase, |J z| ∂volume :=
    abs_integral_le_integral_abs
  have hE2 : (∫ z : Phase, |J z| ∂volume) ≤ ∫ z : Phase, K * |f s z| ∂volume :=
    integral_mono hJ_abs_int hK_major hJ_bound'
  have hE3 : (∫ z : Phase, K * |f s z| ∂volume) = K := by
    rw [integral_const_mul, integral_abs_f_eq_one_of_strongProfile hα hf hsprof, mul_one]
  have hK_bound : K ≤ C * (signRstar row N) ^ (4 - α) := by
    have hIV : IV ≤ CV * (signRstar row N) ^ (4 - α) := hCV hN
    have h3nn : 0 ≤ 3 * (Cψ' * Mρ + 2 * Cψ * Md) := by
      have hMρ0 := hMρ0
      have hMd0 := hMd0
      positivity
    calc K = 3 * (Cψ' * Mρ + 2 * Cψ * Md) * IV := rfl
      _ ≤ 3 * (Cψ' * Mρ + 2 * Cψ * Md) * (CV * (signRstar row N) ^ (4 - α)) :=
          mul_le_mul_of_nonneg_left hIV h3nn
      _ = C * (signRstar row N) ^ (4 - α) := by
          simp only [C]
          ring
  calc |∫ z : Phase, J z ∂volume|
      ≤ ∫ z : Phase, |J z| ∂volume := hE1
    _ ≤ ∫ z : Phase, K * |f s z| ∂volume := hE2
    _ = K := hE3
    _ ≤ C * (signRstar row N) ^ (4 - α) := hK_bound
    _ ≤ C * (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) :=
        mul_le_mul_of_nonneg_left (signRstar_rpow_le (α := α) hrow hd hN) hC0

end RieszChaos
