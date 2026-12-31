module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.Proofs.Mass
public import RieszChaos.Proofs.Centring

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.Proofs (pr_jb_one_le pr_jb_ge pr_jb_rpow_integrable pr_rpow_neg_nat)

/-- The velocity score is the Riesz dual of the derivative of the slice of `log f`. -/
theorem mxo_score_eq {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (z : Phase) :
    velocityScore f s z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun w : Phase => Real.log (f s w)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have hd : Differentiable ℝ (f s) := (hf.schwartz.contDiff s hs).differentiable (by simp)
  have hne : f s z ≠ 0 := (hf.positive s hs z).ne'
  have hlogd : Differentiable ℝ (fun p : Phase => Real.log (f s p)) := fun p =>
    ((hd p).hasFDerivAt.log (hf.positive s hs p).ne').differentiableAt
  have hsl : HasFDerivAt (fun w : Pos => Real.log (f s (z.1, w)))
      ((fderiv ℝ (fun w : Phase => Real.log (f s w)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))
      z.2 :=
    HasFDerivAt.comp (g := fun p : Phase => Real.log (f s p)) z.2 (hlogd (z.1, z.2)).hasFDerivAt
      (hasFDerivAt_prodMk_right z.1 z.2)
  unfold velocityScore gradient
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hsl.fderiv]

/-- The velocity score is continuous on phase space. -/
theorem mxo_score_cont {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : Continuous (fun z : Phase => velocityScore f s z) := by
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun w : Phase => Real.log (f s w)) :=
    (hf.schwartz.contDiff s hs).log (fun x => (hf.positive s hs x).ne')
  have hc : Continuous (fun z : Phase =>
      (fderiv ℝ (fun w : Phase => Real.log (f s w)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    (hlog.continuous_fderiv (by simp)).clm_comp continuous_const
  have heq : (fun z : Phase => velocityScore f s z) = fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun w : Phase => Real.log (f s w)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext fun z => mxo_score_eq hf hs z
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hc

/-- The velocity score is dominated by the derivative of the logarithm. -/
theorem mxo_score_le {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (z : Phase) :
    ‖velocityScore f s z‖ ≤ ‖fderiv ℝ (fun w : Phase => Real.log (f s w)) z‖ := by
  rw [mxo_score_eq hf hs z, LinearIsometryEquiv.norm_map]
  calc _ ≤ ‖fderiv ℝ (fun w : Phase => Real.log (f s w)) z‖ *
        ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (fun w : Phase => Real.log (f s w)) z‖ := by
        rw [ContinuousLinearMap.norm_inr, mul_one]

/-- The score weighted by the density has a polynomial-times-decay bound uniform in time. -/
theorem mxo_score_weight {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore f s z‖ * f s z ≤ C * japaneseBracket z ^ (-(7 : ℝ)) := by
  obtain ⟨k1, C1, hC1, hlog⟩ := hf.log_poly.bound 1 one_pos
  obtain ⟨C2, hC2, hf2⟩ := hf.schwartz.bound 0 (k1 + 7)
  refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun s hs z => ?_⟩
  have hJ : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hJpos : 0 < japaneseBracket z := by linarith
  have h1 : ‖velocityScore f s z‖ ≤ C1 * japaneseBracket z ^ k1 := by
    have := hlog s hs z
    rw [norm_iteratedFDeriv_one] at this
    exact (mxo_score_le hf hs z).trans this
  have h2 : 0 ≤ f s z := (hf.positive s hs z).le
  have h3 : japaneseBracket z ^ (k1 + 7) * ‖f s z‖ ≤ C2 := by
    have := hf2 s hs z
    rwa [norm_iteratedFDeriv_zero] at this
  have he : japaneseBracket z ^ (-(7 : ℝ)) = (japaneseBracket z ^ 7)⁻¹ := by
    rw [show (-(7 : ℝ)) = -((7 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hJpos 7]
  have h4 : (japaneseBracket z ^ k1 * ‖f s z‖) * japaneseBracket z ^ 7 ≤ C2 := by
    calc (japaneseBracket z ^ k1 * ‖f s z‖) * japaneseBracket z ^ 7
        = japaneseBracket z ^ (k1 + 7) * ‖f s z‖ := by ring
      _ ≤ C2 := h3
  have h5 : japaneseBracket z ^ k1 * ‖f s z‖ ≤ C2 * (japaneseBracket z ^ 7)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h4
  rw [he, ← Real.norm_of_nonneg h2]
  calc ‖velocityScore f s z‖ * ‖f s z‖ ≤ (C1 * japaneseBracket z ^ k1) * ‖f s z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = C1 * (japaneseBracket z ^ k1 * ‖f s z‖) := by ring
    _ ≤ C1 * (C2 * (japaneseBracket z ^ 7)⁻¹) := mul_le_mul_of_nonneg_left h5 hC1
    _ = C1 * C2 * (japaneseBracket z ^ 7)⁻¹ := by ring

/-- The Riesz field, as a function of the phase variable, is continuous. -/
theorem mxo_field_cont {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Continuous fun z : Phase => rieszField 2 f s (position z) := by
  obtain ⟨L, _, hL⟩ := hf.field_boundedLipschitz.lipschitz
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  have hd : Continuous fun z : Phase => phaseDist z z0 := by
    unfold phaseDist phaseNorm phaseNormSq
    fun_prop
  have h0 : phaseDist z0 z0 = 0 := by simp [phaseDist, phaseNorm, phaseNormSq]
  have hlim : Tendsto (fun z : Phase => L * phaseDist z z0) (𝓝 z0) (𝓝 0) := by
    have := (hd.const_mul L).tendsto z0
    simpa [h0] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hlim
  exact hL s hs z z0


/-- Integrals against the one-particle measure `f_s dz` are integrals of `f_s g` on phase space. -/
theorem mxo_one_integral {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (g : Phase → ℝ) :
    ∫ z, g z ∂(oneParticleMeasure (f s)) = ∫ z, f s z * g z := by
  unfold oneParticleMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (f s z))
    (ENNReal.measurable_ofReal.comp (hf.schwartz.contDiff s hs).continuous.measurable).aemeasurable
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hf.positive s hs z).le]

/-- The score has integrable norm against the one-particle measure, with a uniform bound. -/
theorem mxo_weight_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {C : ℝ}
    (hC : ∀ z : Phase, ‖velocityScore f s z‖ * f s z ≤ C * japaneseBracket z ^ (-(7 : ℝ))) :
    Integrable (fun z => ‖velocityScore f s z‖) (oneParticleMeasure (f s)) ∧
      ∫ z, ‖velocityScore f s z‖ ∂(oneParticleMeasure (f s)) ≤
        C * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ)) := by
  have hI : Integrable (fun z : Phase => C * japaneseBracket z ^ (-(7 : ℝ))) :=
    (pr_jb_rpow_integrable (r := 7) (by norm_num)).const_mul C
  have hint : Integrable (fun z : Phase => f s z * ‖velocityScore f s z‖) := by
    refine hI.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((hf.schwartz.contDiff s hs).continuous.mul (mxo_score_cont hf hs).norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hf.positive s hs z).le (norm_nonneg _)), mul_comm]
      exact hC z
  have hA : AEMeasurable (fun z => ENNReal.ofReal (f s z)) volume :=
    (ENNReal.measurable_ofReal.comp (hf.schwartz.contDiff s hs).continuous.measurable).aemeasurable
  have hfin : ∀ᵐ z ∂(volume : Measure Phase), ENNReal.ofReal (f s z) < ∞ :=
    Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hgI : Integrable (fun z => ‖velocityScore f s z‖) (oneParticleMeasure (f s)) := by
    unfold oneParticleMeasure
    refine (integrable_withDensity_iff_integrable_smul₀' hA hfin).mpr ?_
    refine hint.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hf.positive s hs z).le, smul_eq_mul]
  refine ⟨hgI, ?_⟩
  rw [mxo_one_integral hf hs (fun z => ‖velocityScore f s z‖)]
  calc ∫ z, f s z * ‖velocityScore f s z‖ ≤ ∫ z : Phase, C * japaneseBracket z ^ (-(7 : ℝ)) :=
        integral_mono hint hI fun z => by
          rw [mul_comm]
          exact hC z
    _ = C * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ)) := integral_const_mul _ _

/-- Coordinates of the product law have the one-particle marginal. -/
theorem mxo_eval_integral {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    (hprob : IsProbabilityMeasure (oneParticleMeasure (f s))) (i : Fin N) {g : Phase → ℝ}
    (hg : Measurable g) :
    ∫ Z, g (Z i) ∂(productLaw f s N) = ∫ z, g z ∂(oneParticleMeasure (f s)) := by
  have hmap : Measure.map (fun Z : Config N => Z i)
      (Measure.pi fun _ : Fin N => oneParticleMeasure (f s)) = oneParticleMeasure (f s) := by
    have : ∀ _ : Fin N, IsProbabilityMeasure (oneParticleMeasure (f s)) := fun _ => hprob
    exact (measurePreserving_eval (fun _ : Fin N => oneParticleMeasure (f s)) i).map_eq
  change ∫ Z, g (Z i) ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (f s)) = _
  calc ∫ Z, g (Z i) ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (f s))
      = ∫ z, g z ∂(Measure.map (fun Z : Config N => Z i)
          (Measure.pi fun _ : Fin N => oneParticleMeasure (f s))) :=
        (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [hmap]


/-- The one-particle self-field term is measurable in the configuration. -/
theorem mxo_self_meas {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    Measurable (fun Z : Config N => varSupSelfField f s Z) := by
  have hc : Continuous (fun z : Phase => inner ℝ (velocityScore f s z)
      (rieszField 2 f s (position z))) :=
    (mxo_score_cont hf hs).inner (mxo_field_cont hf hs)
  unfold varSupSelfField
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    hc.measurable.comp (measurable_pi_apply i))

/-- The one-particle self-field term is integrable in the configuration, with an `N`-free
bound on its first norm (TeX 2183-2199 correction, `varSup_overlap_self` in first norm). -/
theorem mxo_self_L1 {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (hprob : IsProbabilityMeasure (oneParticleMeasure (f s)))
    {BE C : ℝ} (hBE0 : 0 ≤ BE) (hBE : ∀ z : Phase, ‖rieszField 2 f s (position z)‖ ≤ BE)
    (hC0 : 0 ≤ C) (hC : ∀ z : Phase, ‖velocityScore f s z‖ * f s z ≤ C * japaneseBracket z ^ (-(7 : ℝ)))
    (N : ℕ) :
    Integrable (fun Z : Config N => varSupSelfField f s Z) (productLaw f s N) ∧
      ∫ Z, |varSupSelfField f s Z| ∂(productLaw f s N) ≤
        BE * (C * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ))) := by
  obtain ⟨hψI, hψint⟩ := mxo_weight_integrable hf hs hC
  set I := ∫ z, ‖velocityScore f s z‖ ∂(oneParticleMeasure (f s)) with hI
  set c := C * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ)) with hc
  have hI0 : 0 ≤ I := integral_nonneg fun z => norm_nonneg _
  have hcoord (i : Fin N) : Integrable (fun Z : Config N => ‖velocityScore f s (Z i)‖)
      (productLaw f s N) := by
    have hmp := measurePreserving_eval (fun _ : Fin N => oneParticleMeasure (f s)) i
    have : ∀ _ : Fin N, IsProbabilityMeasure (oneParticleMeasure (f s)) := fun _ => hprob
    exact (hmp.integrable_comp (mxo_score_cont hf hs).norm.measurable.aestronglyMeasurable).mpr hψI
  have hVm := mxo_self_meas hf hs N
  have hG : Integrable (fun Z : Config N => BE * ((N : ℝ)⁻¹ *
      ∑ i : Fin N, ‖velocityScore f s (Z i)‖)) (productLaw f s N) :=
    ((integrable_finsetSum _ fun i _ => hcoord i).const_mul _).const_mul _
  have hVb : ∀ Z : Config N, ‖varSupSelfField f s Z‖ ≤
      BE * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖velocityScore f s (Z i)‖) := by
    intro Z
    rw [Real.norm_eq_abs]
    unfold varSupSelfField
    have hinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    calc |(N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
          (rieszField 2 f s (position (Z i)))|
        = (N : ℝ)⁻¹ * |∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
          (rieszField 2 f s (position (Z i)))| := by
          rw [abs_mul, abs_of_nonneg hinv]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |inner ℝ (velocityScore f s (Z i))
          (rieszField 2 f s (position (Z i)))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖velocityScore f s (Z i)‖ * BE :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hBE _) (norm_nonneg _))) hinv
      _ = BE * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖velocityScore f s (Z i)‖) := by
          rw [← Finset.sum_mul]; ring
  have hVI : Integrable (fun Z : Config N => varSupSelfField f s Z) (productLaw f s N) :=
    hG.mono' hVm.aestronglyMeasurable (Eventually.of_forall fun Z => by
      simpa only [Real.norm_eq_abs] using hVb Z)
  refine ⟨hVI, ?_⟩
  have hsum : ∫ Z, BE * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖velocityScore f s (Z i)‖)
      ∂(productLaw f s N) = BE * ((N : ℝ)⁻¹ * ((N : ℝ) * I)) := by
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hcoord i]
    congr 2
    have : ∀ i : Fin N, ∫ Z, ‖velocityScore f s (Z i)‖ ∂(productLaw f s N) = I := fun i =>
      mxo_eval_integral hprob i (g := fun z => ‖velocityScore f s z‖)
        (mxo_score_cont hf hs).norm.measurable
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hfac : (N : ℝ)⁻¹ * ((N : ℝ) * I) ≤ I := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hI0]
    · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hN', one_mul]
  calc ∫ Z, |varSupSelfField f s Z| ∂(productLaw f s N)
      ≤ ∫ Z, BE * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖velocityScore f s (Z i)‖) ∂(productLaw f s N) :=
        integral_mono hVI.abs hG fun Z => by simpa only [Real.norm_eq_abs] using hVb Z
    _ = BE * ((N : ℝ)⁻¹ * ((N : ℝ) * I)) := hsum
    _ ≤ BE * I := mul_le_mul_of_nonneg_left hfac hBE0
    _ ≤ BE * c := mul_le_mul_of_nonneg_left hψint hBE0

end RieszChaos.ProofsB.Mxw
