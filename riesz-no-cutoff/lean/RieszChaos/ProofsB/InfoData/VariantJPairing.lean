module
public import RieszChaos.ProofsB.InfoData.VariantOperatorCentring
public import RieszChaos.ProofsB.InfoGram.ShortJTestPairing
public import RieszChaos.ProofsB.InfoGram.ShortJTimeIntegrable

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {T : ℝ} {μ : Measure Phase} [IsFiniteMeasure μ]
theorem w1_variant_inner_bs (D : W1VariantOperatorData T μ) {s : ℝ}
    (hs : s ∈ fixedTimeInterval T)
    (hSch : IsSchurKernel μ (D.K s))
    (g k : Lp ℝ 2 μ) :
    inner ℝ g (b_s D.Tfam s k) =
      ∫ p : Phase × Phase, bKernel (D.K) s p.1 p.2 *
        (k : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(μ.prod μ) := by
  set K : Phase → Phase → ℝ := D.K s with hK
  have hrep : RepresentsIntegralOperator K (D.Tfam s) := D.propagator.represents s hs
  have hI : ∀ a b : Lp ℝ 2 μ, Integrable (fun p : Phase × Phase => K p.1 p.2 * (a : Phase → ℝ) p.2 *
      (b : Phase → ℝ) p.1) ((μ.prod μ)) :=
    fun a b => RieszChaos.Proofs.op_integrable_schur_mul hSch.measurable hSch.row hSch.column a b
  -- first summand: ⟪g, T k⟫
  have h1 : inner ℝ g (D.Tfam s k) = ∫ p : Phase × Phase, K p.1 p.2 * (k : Phase → ℝ) p.2 *
      (g : Phase → ℝ) p.1 ∂((μ.prod μ)) := by
    rw [real_inner_comm]
    exact RieszChaos.Proofs.op_inner_eq_integral hrep k g (hI k g)
  -- second summand: ⟪g, T^* k⟫ = ⟪T g, k⟫
  have hsw : ∫ p : Phase × Phase, K p.2 p.1 * (g : Phase → ℝ) p.1 * (k : Phase → ℝ) p.2
      ∂((μ.prod μ)) = ∫ p : Phase × Phase, K p.1 p.2 * (g : Phase → ℝ) p.2 * (k : Phase → ℝ) p.1
      ∂((μ.prod μ)) :=
    integral_prod_swap (fun q : Phase × Phase => K q.1 q.2 * (g : Phase → ℝ) q.2 * (k : Phase → ℝ) q.1)
  have h2 : inner ℝ g ((ContinuousLinearMap.adjoint (D.Tfam s)) k) = ∫ p : Phase × Phase,
      K p.2 p.1 * (k : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂((μ.prod μ)) := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      RieszChaos.Proofs.op_inner_eq_integral hrep g k (hI g k), ← hsw]
    congr 1
    ext p
    ring
  have hI2 : Integrable (fun p : Phase × Phase => K p.2 p.1 * (k : Phase → ℝ) p.2 *
      (g : Phase → ℝ) p.1) ((μ.prod μ)) := by
    refine ((hI g k).swap).congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hb : b_s D.Tfam s k = D.Tfam s k + (ContinuousLinearMap.adjoint (D.Tfam s)) k := rfl
  rw [hb, inner_add_right, h1, h2, ← integral_add (hI k g) hI2]
  congr 1
  ext p
  simp only [bKernel, symmetrisedKernel, transposedKernel]
  ring

theorem w1_variant_J_test_pairing 
    (D : W1VariantOperatorData T μ)
    (hSchur : ∀ s∈fixedTimeInterval T,IsSchurKernel μ (D.K s))
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (ht0 : 0 ≤ t)
    {G K : Lp ℝ 2 μ} {φ ψ : Phase → ℝ}
    (hI : Integrable (fun q : ℝ×(Phase×Phase) =>
      bKernel (D.K) q.1 q.2.1 q.2.2 * ψ q.2.2 * φ q.2.1)
      ((volume.restrict (Ioc 0 t)).prod (μ.prod μ)))
    (hGφ : (G : Phase → ℝ) =ᵐ[μ] φ) (hKψ : (K : Phase → ℝ) =ᵐ[μ] ψ) :
    inner ℝ G (J_t D.Tfam t K) = ∫ p, J_kernel (D.K) t p.1 p.2 * ψ p.2 * φ p.1
        ∂(μ.prod μ) := by
  have hsub : Set.uIcc 0 t ⊆ fixedTimeInterval T := by
    rw [Set.uIcc_of_le ht0]
    exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have hIb : IntervalIntegrable (fun s => b_s D.Tfam s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    have hT : ContinuousOn D.Tfam (Set.uIcc 0 t) := D.T_continuous.mono hsub
    exact hT.add (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hT)
  have h1 : inner ℝ G (J_t D.Tfam t K) = ∫ s in (0 : ℝ)..t, inner ℝ G (b_s D.Tfam s K) := by
    have hc := ((innerSL ℝ G).comp
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) K)).intervalIntegral_comp_comm hIb
    simpa [J_t] using hc.symm
  have h2 : ∀ s ∈ Set.uIcc 0 t, inner ℝ G (b_s D.Tfam s K) =
      ∫ p, bKernel (D.K) s p.1 p.2 * ψ p.2 * φ p.1
        ∂(μ.prod μ) := by
    intro s hs
    rw [w1_variant_inner_bs D (hsub hs) (hSchur s (hsub hs)) G K]
    apply integral_congr_ae
    have e1 : ∀ᵐ p ∂(μ.prod μ),
        (K : Phase → ℝ) p.2 = ψ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hKψ
    have e2 : ∀ᵐ p ∂(μ.prod μ),
        (G : Phase → ℝ) p.1 = φ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hGφ
    filter_upwards [e1, e2] with p hp1 hp2
    rw [hp1, hp2]
  rw [h1, intervalIntegral.integral_congr h2]
  rw [intervalIntegral.integral_of_le ht0,integral_integral_swap hI]
  congr 1
  ext p
  rw [J_kernel,intervalIntegral.integral_of_le ht0,integral_mul_const,integral_mul_const]


theorem w1_variant_lint_time_row {K : ℝ → Phase → Phase → ℝ} {C : ENNReal} {t : ℝ}
    (hsub : Set.uIoc 0 t ⊆ fixedTimeInterval T)
    (hKm : ∀ s ∈ fixedTimeInterval T, Measurable (Function.uncurry (K s)))
    (hrow : ∀ s ∈ fixedTimeInterval T, ∀ z, ∫⁻ z', ‖K s z z'‖ₑ ∂μ ≤ C)
    (hJm : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ))) :
    ∫⁻ q, ‖K q.1 q.2.1 q.2.2‖ₑ ∂((volume.restrict (Set.uIoc 0 t)).prod
        (μ.prod μ))
      ≤ C * μ Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ := by
  rw [lintegral_prod _ (hJm.eNorm)]
  calc ∫⁻ s, ∫⁻ p, ‖K s p.1 p.2‖ₑ ∂(μ.prod μ)
        ∂(volume.restrict (Set.uIoc 0 t))
      ≤ ∫⁻ _s, C * μ Set.univ ∂(volume.restrict (Set.uIoc 0 t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        exact tb_lint_row (hKm s (hsub hs)) (hrow s (hsub hs))
    _ = C * μ Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ :=
        lintegral_const _

/-- Time-joint column bound on `uIoc 0 t × μ × μ`. -/
theorem w1_variant_lint_time_col {K : ℝ → Phase → Phase → ℝ} {C : ENNReal} {t : ℝ}
    (hsub : Set.uIoc 0 t ⊆ fixedTimeInterval T)
    (hKm : ∀ s ∈ fixedTimeInterval T, Measurable (Function.uncurry (K s)))
    (hcol : ∀ s ∈ fixedTimeInterval T, ∀ z', ∫⁻ z, ‖K s z z'‖ₑ ∂μ ≤ C)
    (hJm : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.2 q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ))) :
    ∫⁻ q, ‖K q.1 q.2.2 q.2.1‖ₑ ∂((volume.restrict (Set.uIoc 0 t)).prod
        (μ.prod μ))
      ≤ C * μ Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ := by
  rw [lintegral_prod _ (hJm.eNorm)]
  calc ∫⁻ s, ∫⁻ p, ‖K s p.2 p.1‖ₑ ∂(μ.prod μ)
        ∂(volume.restrict (Set.uIoc 0 t))
      ≤ ∫⁻ _s, C * μ Set.univ ∂(volume.restrict (Set.uIoc 0 t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        exact tb_lint_col (hKm s (hsub hs)) (hcol s (hsub hs))
    _ = C * μ Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ :=
        lintegral_const _


theorem w1_variant_bK_integrable_time 
    (D : W1VariantOperatorData T μ)
    (hSchur : ∀ s∈fixedTimeInterval T,IsSchurKernel μ (D.K s))
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (ht0 : 0 ≤ t)
    {C : ENNReal} (hCfin : C < ⊤)
    (hrow : ∀ s ∈ fixedTimeInterval T, ∀ z,
      ∫⁻ z', ‖D.K s z z'‖ₑ ∂μ ≤ C)
    (hcol : ∀ s ∈ fixedTimeInterval T, ∀ z',
      ∫⁻ z, ‖D.K s z z'‖ₑ ∂μ ≤ C)
    (hK : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      D.K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ)))
    {g k : Phase → ℝ} (hg : Continuous g) (hk : Continuous k) {Mg Mk : ℝ}
    (hgM : ∀ z, |g z| ≤ Mg) (hkM : ∀ z, |k z| ≤ Mk) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
        bKernel (D.K) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ)) := by
  have hsub : Set.uIoc 0 t ⊆ fixedTimeInterval T := by
    intro s hs
    rw [Set.uIoc_of_le ht0] at hs
    exact ⟨hs.1.le, le_trans hs.2 ht.2⟩
  have hKm : ∀ s ∈ fixedTimeInterval T,
      Measurable (Function.uncurry (D.K s)) :=
    fun s hs => (hSchur s hs).measurable
  have hswap : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ))
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ)) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := μ)
      (ν := μ))
  have hKs := hK.comp_measurePreserving hswap
  have hb_meas : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      bKernel (D.K) q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ)) :=
    hK.add hKs
  have hF : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      bKernel (D.K) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ)) :=
    (hb_meas.mul (hk.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable).mul
      (hg.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable
  refine ⟨hF, ?_⟩
  unfold HasFiniteIntegral
  have hc : ENNReal.ofReal Mk * ENNReal.ofReal Mg < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hpt : ∀ q : ℝ × (Phase × Phase), ‖bKernel (D.K) q.1 q.2.1 q.2.2 *
      k q.2.2 * g q.2.1‖ₑ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg *
        (‖D.K q.1 q.2.1 q.2.2‖ₑ + ‖D.K q.1 q.2.2 q.2.1‖ₑ) :=
    fun q => tb_bK_bound (K := D.K q.1) hkM hgM q.2.1 q.2.2
  have hA := w1_variant_lint_time_row (K := fun s => D.K s) (C := C) hsub hKm hrow hK
  have hB := w1_variant_lint_time_col (K := fun s => D.K s) (C := C) hsub hKm hcol hKs
  have hν : volume.restrict (Set.uIoc 0 t) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le ht0]; exact measure_Ioc_lt_top
  have hbd : C * μ Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hCfin (measure_lt_top _ _)) hν
  calc ∫⁻ q, ‖bKernel (D.K) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ))
        ≤ ∫⁻ q, ENNReal.ofReal Mk * ENNReal.ofReal Mg *
            (‖D.K q.1 q.2.1 q.2.2‖ₑ + ‖D.K q.1 q.2.2 q.2.1‖ₑ)
          ∂((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal Mk * ENNReal.ofReal Mg * (∫⁻ q, ‖D.K q.1 q.2.1 q.2.2‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ))
        + ∫⁻ q, ‖D.K q.1 q.2.2 q.2.1‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod (μ.prod μ))) := by
        rw [lintegral_const_mul' _ _ hc.ne, lintegral_add_left' hK.eNorm]
    _ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg * (C * μ Set.univ *
          volume.restrict (Set.uIoc 0 t) Set.univ + C * μ Set.univ *
          volume.restrict (Set.uIoc 0 t) Set.univ) := by
        gcongr
    _ < ⊤ := ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2 ⟨hbd, hbd⟩)



end RieszChaos.ProofsB
