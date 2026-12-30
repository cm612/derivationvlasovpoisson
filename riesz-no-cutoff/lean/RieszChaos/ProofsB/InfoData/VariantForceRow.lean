module
public import RieszChaos.ProofsB.InfoData.AffinityForceRow
public import RieszChaos.Information.VariantPowerDefs

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Uniformly in the cutoff and in 1<α≤2 the only singular majorant
needed for first force moments is the uncut Coulomb norm. -/
theorem w1_variant_kernel_dom (α ρ : ℝ) (χ : ℝ→ℝ) (hχ : VariantTailCutoff χ)
    (hα : 1<α ∧ α≤2) (hρ : 0≤ρ) (z : Pos) :
    ‖variantKernel α ρ χ z‖≤‖rieszKernel 2 z‖+1 := by
  have hb : ‖variantKernel α ρ χ z‖≤‖rieszKernel α z‖ := by
    by_cases hr : ρ=0
    · simp [hr]
    · exact norm_variantKernel_le hχ (lt_of_le_of_ne hρ (Ne.symm hr)) z
  refine hb.trans ?_
  by_cases hz : z=0
  · simp [hz,rieszKernel_zero]
  have hzp : 0<‖z‖ := norm_pos_iff.mpr hz
  rw [norm_rieszKernel α hz,norm_rieszKernel 2 hz]
  by_cases h : ‖z‖≤1
  · exact (Real.rpow_le_rpow_of_exponent_ge hzp h (by linarith [hα.2] : -(2:ℝ)≤ -α)).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by linarith [hα.1] : -α≤0)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hzp.le _))

/-- Actual variant kernel norm is Borel for each allowed cutoff. -/
theorem w1_variant_kernel_norm_measurable (α ρ : ℝ) (χ : ℝ→ℝ)
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ) :
    Measurable (fun z : Pos=>‖variantKernel α ρ χ z‖) := by
  have hR : (fun z : Pos=>‖rieszKernel α z‖) = fun z=>‖z‖^(-α) := by
    funext z
    by_cases hz : z=0
    · simp [hz,rieszKernel_zero,Real.zero_rpow (show -α≠0 by linarith)]
    · exact norm_rieszKernel α hz
  by_cases hr : ρ=0
  · simp_rw [hr,variantKernel_of_zero_cutoff,hR]
    exact continuous_norm.measurable.pow_const _
  have hp : 0<ρ := lt_of_le_of_ne hρ (Ne.symm hr)
  have hχm : Measurable (fun z : Pos=>χ (‖z‖/ρ)) := by
    have hc : Continuous (fun z : Pos=>‖z‖/ρ) := continuous_norm.div_const _
    exact (hχ.contDiffOn.continuousOn.comp_continuous hc (fun z=>div_nonneg (norm_nonneg z) hρ)).measurable
  have he : (fun z : Pos=>‖variantKernel α ρ χ z‖)=fun z=>|χ (‖z‖/ρ)| *‖z‖^(-α) := by
    funext z
    rw [variantKernel_of_pos hp,norm_smul,Real.norm_eq_abs]
    exact congrArg (fun r=>|χ (‖z‖/ρ)| *r) (congrFun hR z)
  rw [he]
  exact (continuous_abs.measurable.comp hχm).mul (continuous_norm.measurable.pow_const _)

/-- Uniform variant reference-density domination, without assuming the
per-N field and score constants are uniform. -/
theorem w1_variantQ_W_dom {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) :
    ∃ B : ℝ,1≤B ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),2≤N →
      t∈fixedTimeInterval T→∀ z,fixedQ choice (variantDatumProfile x N) N t z≤B*fixedW z := by
  obtain ⟨C,hC,hdec⟩ := hx.rapid_decay 0 (Nat.zero_le _) 8
  let B := 1+C*Real.pi^3/6
  have hB : 1≤B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,hB,?_⟩
  intro choice N t hN ht z
  have hd := hdec N hN t ht z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (hx.positive N hN t ht z).le] at hd
  have hp : 0<(japaneseBracket z)^8 := pow_pos (japaneseBracket_pos z) _
  have hF : variantDatumProfile x N t z≤B*fixedW z := by
    unfold fixedW
    have h₁ : C/(japaneseBracket z)^8≤B*(6/Real.pi^3/(japaneseBracket z)^8) := by
      have h₂ : C≤B*(6/Real.pi^3) := by
        unfold B
        field_simp [Real.pi_ne_zero]
        nlinarith [Real.pi_pos]
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right h₂ hp.le
    exact ((le_div_iff₀ hp).2 (by simpa only [mul_comm] using hd)).trans h₁
  cases choice with
  | pure => exact hF
  | mixture =>
    rw [fixedQ_mixture]
    have hW : fixedW z≤B*fixedW z := le_mul_of_one_le_left (fixedW_pos z).le hB
    calc
      _ ≤ (1-(N:ℝ)⁻¹)*(B*fixedW z)+(N:ℝ)⁻¹*(B*fixedW z) :=
        add_le_add (mul_le_mul_of_nonneg_left hF (one_sub_inv_nat_nonneg N))
          (mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr (Nat.cast_nonneg N)))
      _ = _ := by ring

/-- Uniform first singular force moment of the actual variant Q_t.
The estimate works for zero and nonzero cutoffs with the same constant. -/
theorem w1_variant_force_row {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),2≤N →
      t∈fixedTimeInterval T→∀ y : Pos,
      ∫⁻ z : Phase,ENNReal.ofReal ‖variantKernel (α N) (ρ N) χ (y-position z)‖
        ∂oneParticleMeasure (fixedQ choice (variantDatumProfile x N) N t)≤ENNReal.ofReal C := by
  obtain ⟨B,hB,hdom⟩ := w1_variantQ_W_dom hx
  obtain ⟨C,hC,hrow⟩ := w1_fixedW_force_row
  refine ⟨B*(C+1),by positivity,?_⟩
  intro choice N t hN ht y
  let q := fixedQ choice (variantDatumProfile x N) N t
  let K := fun z : Phase=>ENNReal.ofReal ‖rieszKernel 2 (y-position z)‖
  have hq : Measurable q := by
    cases choice
    · exact (hx.contDiff_time N hN t ht).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time N hN t ht).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hK : Measurable K := by
    unfold K
    simp_rw [w1_coulomb_norm]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_const.sub continuous_fst).norm.measurable).pow_const _)
  have hq' : Measurable (fun z : Phase=>ENNReal.ofReal (q z)) := ENNReal.measurable_ofReal.comp hq
  have hW' : Measurable (fun z : Phase=>ENNReal.ofReal (fixedW z)) := ENNReal.measurable_ofReal.comp fixedW_measurable
  have hKV : Measurable (fun z : Phase=>ENNReal.ofReal ‖variantKernel (α N) (ρ N) χ (y-position z)‖) :=
    ENNReal.measurable_ofReal.comp ((w1_variant_kernel_norm_measurable _ _ _ hχ (hα N hN).1 (hρ N hN)).comp
      (continuous_const.sub continuous_fst).measurable)
  have hWV : Measurable (fun z : Phase=>ENNReal.ofReal (fixedW z)*(K z+1)) :=
    hW'.mul (hK.add measurable_const)
  change ∫⁻ z,ENNReal.ofReal ‖variantKernel (α N) (ρ N) χ (y-position z)‖ ∂oneParticleMeasure q≤_
  unfold oneParticleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hq' hKV]
  calc
    _ ≤ ∫⁻ z,ENNReal.ofReal B*(ENNReal.ofReal (fixedW z)*(K z+1)) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (q z)*ENNReal.ofReal ‖variantKernel (α N) (ρ N) χ (y-position z)‖≤
        ENNReal.ofReal B*(ENNReal.ofReal (fixedW z)*(K z+1))
      rw [←mul_assoc,←ENNReal.ofReal_mul (zero_le_one.trans hB)]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hdom choice N t hN ht z))
      rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (norm_nonneg _) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (w1_variant_kernel_dom _ _ _ hχ (hα N hN) (hρ N hN) _)
    _ = ENNReal.ofReal B*(∫⁻ z,ENNReal.ofReal (fixedW z)*(K z+1)) := by rw [lintegral_const_mul _ hWV]
    _ ≤ ENNReal.ofReal B*ENNReal.ofReal (C+1) := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      have H := hrow y
      change ∫⁻ z,K z ∂oneParticleMeasure fixedW≤_ at H
      unfold oneParticleMeasure at H
      rw [lintegral_withDensity_eq_lintegral_mul _ hW' hK] at H
      have hmass : ∫⁻ z : Phase,ENNReal.ofReal (fixedW z)=1 := by
        rw [←ofReal_integral_eq_lintegral_ofReal fixedW_integrable (ae_of_all _ fun _=>(fixedW_pos _).le),
          fixedW_integral_one,ENNReal.ofReal_one]
      simp_rw [mul_add,mul_one]
      have hWK : Measurable (fun z : Phase=>ENNReal.ofReal (fixedW z)*K z) := hW'.mul hK
      rw [lintegral_add_left hWK,hmass,ENNReal.ofReal_add hC zero_le_one,ENNReal.ofReal_one]
      exact add_le_add_left H _
    _ = _ := by rw [←ENNReal.ofReal_mul (zero_le_one.trans hB)]

end RieszChaos.ProofsB
