module

public import RieszChaos.Proofs.TbLink
public import RieszChaos.Proofs.TbMeas
public import RieszChaos.Proofs.TbGram2
public import RieszChaos.Proofs.TbGrid3
public import RieszChaos.ProofsB.UniformPulledBack

/-!
# Kernel of `J_t` on bounded test functions (brief `tb_link`, step 2)

`⟪G, J_t K⟫ = ∬ J_kernel t z z' * ψ z' * φ z` for bounded continuous representatives
(`tb_lp_link`); the constant parts vanish (`tb_J_zero_left/right`). Uses the uniform Schur
bound `pulledBackKernel_uniform_schur` for the time-joint Fubini (`tb_time_swap`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform Schur bound on the profile interval (`pulledBackKernel_uniform_schur`). -/
theorem tb_schur_unif (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z', ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C ∧
        ∀ z' : Phase, ∫⁻ z, ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C := by
  have hα : IsRieszExponent 2 := by unfold IsRieszExponent; norm_num
  exact ProofsB.pulledBackKernel_uniform_schur h.toC2 hα D.frame

/-- Row bound: `∫∫ ‖K z z'‖ ≤ C · μ(univ)`. -/
theorem tb_lint_row {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ} {C : ENNReal}
    (hKm : Measurable (Function.uncurry K)) (hrow : ∀ z, ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ C) :
    ∫⁻ p, ‖K p.1 p.2‖ₑ ∂(μ.prod μ) ≤ C * μ Set.univ := by
  have hm : Measurable (fun p : Phase × Phase => ‖K p.1 p.2‖ₑ) := hKm.eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ ∂μ ∂μ ≤ ∫⁻ _x, C ∂μ := lintegral_mono fun x => hrow x
    _ = C * μ Set.univ := lintegral_const C

/-- Column bound: `∫∫ ‖K z' z‖ ≤ C · μ(univ)`. -/
theorem tb_lint_col {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ} {C : ENNReal}
    (hKm : Measurable (Function.uncurry K)) (hcol : ∀ z', ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ C) :
    ∫⁻ p, ‖K p.2 p.1‖ₑ ∂(μ.prod μ) ≤ C * μ Set.univ := by
  have hm : Measurable (fun p : Phase × Phase => ‖K p.2 p.1‖ₑ) :=
    (hKm.comp measurable_swap).eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ‖K y x‖ₑ ∂μ ∂μ ≤ ∫⁻ _x, C ∂μ := lintegral_mono fun x => hcol x
    _ = C * μ Set.univ := lintegral_const C

/-- Time-joint row bound on `uIoc 0 t × μ × μ`. -/
theorem tb_lint_time_row {K : ℝ → Phase → Phase → ℝ} {C : ENNReal} {t : ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hsub : Set.uIoc 0 t ⊆ profileTimeInterval T)
    (hKm : ∀ s ∈ profileTimeInterval T, Measurable (Function.uncurry (K s)))
    (hrow : ∀ s ∈ profileTimeInterval T, ∀ z, ∫⁻ z', ‖K s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    (hJm : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) :
    ∫⁻ q, ‖K q.1 q.2.1 q.2.2‖ₑ ∂((volume.restrict (Set.uIoc 0 t)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ≤ C * vlasovMeasure f 0 Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ := by
  rw [lintegral_prod _ (hJm.eNorm)]
  calc ∫⁻ s, ∫⁻ p, ‖K s p.1 p.2‖ₑ ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        ∂(volume.restrict (Set.uIoc 0 t))
      ≤ ∫⁻ _s, C * vlasovMeasure f 0 Set.univ ∂(volume.restrict (Set.uIoc 0 t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        exact tb_lint_row (hKm s (hsub hs)) (hrow s (hsub hs))
    _ = C * vlasovMeasure f 0 Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ :=
        lintegral_const _

/-- Time-joint column bound on `uIoc 0 t × μ × μ`. -/
theorem tb_lint_time_col {K : ℝ → Phase → Phase → ℝ} {C : ENNReal} {t : ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hsub : Set.uIoc 0 t ⊆ profileTimeInterval T)
    (hKm : ∀ s ∈ profileTimeInterval T, Measurable (Function.uncurry (K s)))
    (hcol : ∀ s ∈ profileTimeInterval T, ∀ z', ∫⁻ z, ‖K s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    (hJm : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.2 q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) :
    ∫⁻ q, ‖K q.1 q.2.2 q.2.1‖ₑ ∂((volume.restrict (Set.uIoc 0 t)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ≤ C * vlasovMeasure f 0 Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ := by
  rw [lintegral_prod _ (hJm.eNorm)]
  calc ∫⁻ s, ∫⁻ p, ‖K s p.2 p.1‖ₑ ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        ∂(volume.restrict (Set.uIoc 0 t))
      ≤ ∫⁻ _s, C * vlasovMeasure f 0 Set.univ ∂(volume.restrict (Set.uIoc 0 t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        exact tb_lint_col (hKm s (hsub hs)) (hcol s (hsub hs))
    _ = C * vlasovMeasure f 0 Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ :=
        lintegral_const _

/-- Sections of a kernel with finite row/column Schur bound are integrable. -/
theorem tb_slice_row {μ : Measure Phase} [IsFiniteMeasure μ] {K : Phase → Phase → ℝ} {C : ENNReal}
    (hKm : Measurable (Function.uncurry K)) (hrow : ∀ z, ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ C) (hC : C < ⊤)
    (x : Phase) : Integrable (fun y => K x y) μ :=
  by
  refine ⟨(hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  exact lt_of_le_of_lt (hrow x) hC

theorem tb_slice_col {μ : Measure Phase} [IsFiniteMeasure μ] {K : Phase → Phase → ℝ} {C : ENNReal}
    (hKm : Measurable (Function.uncurry K)) (hcol : ∀ z', ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ C) (hC : C < ⊤)
    (y : Phase) : Integrable (fun x => K x y) μ :=
  by
  refine ⟨(hKm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  exact lt_of_le_of_lt (hcol y) hC

/-- Joint measurability of `bKernel` on `uIoc 0 t × μ × μ` (as in `tb_J_aesm_pathloss`). -/
theorem tb_bK_aesm (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
        bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem_profile h
  have hjoint := tb_pulled_aesm h D.frame h0 ht
  have hswap : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := vlasovMeasure f 0)
      (ν := vlasovMeasure f 0))
  have hbK := hjoint.add (hjoint.comp_measurePreserving hswap)
  exact hbK

/-- Pointwise bound of the symmetrised kernel times bounded test functions. -/
theorem tb_bK_bound {K : Phase → Phase → ℝ} {Mk Mg : ℝ} {g k : Phase → ℝ}
    (hkM : ∀ z, |k z| ≤ Mk) (hgM : ∀ z, |g z| ≤ Mg) (a b : Phase) :
    ‖(K a b + K b a) * k b * g a‖ₑ ≤
      ENNReal.ofReal Mk * ENNReal.ofReal Mg * (‖K a b‖ₑ + ‖K b a‖ₑ) := by
  have hk' : ‖k b‖ₑ ≤ ENNReal.ofReal Mk := by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hkM b)
  have hg' : ‖g a‖ₑ ≤ ENNReal.ofReal Mg := by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hgM a)
  rw [eNorm_mul, eNorm_mul]
  calc ‖K a b + K b a‖ₑ * ‖k b‖ₑ * ‖g a‖ₑ
      ≤ (‖K a b‖ₑ + ‖K b a‖ₑ) * ENNReal.ofReal Mk * ENNReal.ofReal Mg := by
        gcongr
        exact eNorm_add_le _ _
    _ = _ := by ring


/-- Joint integrability of the time-integrated symmetrised kernel against bounded test functions. -/
theorem tb_bK_integrable_time [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {g k : Phase → ℝ} (hg : Continuous g) (hk : Continuous k) {Mg Mk : ℝ}
    (hgM : ∀ z, |g z| ≤ Mg) (hkM : ∀ z, |k z| ≤ Mk) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
        bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  obtain ⟨C, hCfin, hb⟩ := tb_schur_unif h D
  have hsub : Set.uIoc 0 t ⊆ profileTimeInterval T := by
    intro s hs
    rw [Set.uIoc_of_le ht0] at hs
    exact ⟨hs.1.le, le_trans hs.2 ht.2⟩
  have hKm : ∀ s ∈ profileTimeInterval T,
      Measurable (Function.uncurry (pulledBackKernel 2 f D.Φ s)) :=
    fun s hs => (D.kernel_schur s hs).measurable
  have hrow : ∀ s ∈ profileTimeInterval T, ∀ z,
      ∫⁻ z', ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C :=
    fun s hs z => (hb s hs z).1
  have hcol : ∀ s ∈ profileTimeInterval T, ∀ z',
      ∫⁻ z, ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C :=
    fun s hs z' => (hb s hs z').2 z'
  have hK := tb_pulled_aesm h D.frame (tb_zero_mem_profile h) ht
  have hswap : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := vlasovMeasure f 0)
      (ν := vlasovMeasure f 0))
  have hKs := hK.comp_measurePreserving hswap
  have hF : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    ((tb_bK_aesm h D ht).mul (hk.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable).mul
      (hg.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable
  refine ⟨hF, ?_⟩
  unfold HasFiniteIntegral
  have hc : ENNReal.ofReal Mk * ENNReal.ofReal Mg < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hpt : ∀ q : ℝ × (Phase × Phase), ‖bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 *
      k q.2.2 * g q.2.1‖ₑ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg *
        (‖pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2‖ₑ + ‖pulledBackKernel 2 f D.Φ q.1 q.2.2 q.2.1‖ₑ) :=
    fun q => tb_bK_bound (K := pulledBackKernel 2 f D.Φ q.1) hkM hgM q.2.1 q.2.2
  have hA := tb_lint_time_row (K := fun s => pulledBackKernel 2 f D.Φ s) (C := C) hsub hKm hrow hK
  have hB := tb_lint_time_col (K := fun s => pulledBackKernel 2 f D.Φ s) (C := C) hsub hKm hcol hKs
  have hν : volume.restrict (Set.uIoc 0 t) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le ht0]; exact measure_Ioc_lt_top
  have hbd : C * vlasovMeasure f 0 Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hCfin (measure_lt_top _ _)) hν
  calc ∫⁻ q, ‖bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        ≤ ∫⁻ q, ENNReal.ofReal Mk * ENNReal.ofReal Mg *
            (‖pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2‖ₑ + ‖pulledBackKernel 2 f D.Φ q.1 q.2.2 q.2.1‖ₑ)
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal Mk * ENNReal.ofReal Mg * (∫⁻ q, ‖pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        + ∫⁻ q, ‖pulledBackKernel 2 f D.Φ q.1 q.2.2 q.2.1‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) := by
        rw [lintegral_const_mul' _ _ hc.ne, lintegral_add_left' hK.eNorm]
    _ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg * (C * vlasovMeasure f 0 Set.univ *
          volume.restrict (Set.uIoc 0 t) Set.univ + C * vlasovMeasure f 0 Set.univ *
          volume.restrict (Set.uIoc 0 t) Set.univ) := by
        gcongr
    _ < ⊤ := ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2 ⟨hbd, hbd⟩)

/-- The time-integrated kernel `J_kernel t` is integrable on `μ × μ`. -/
theorem tb_J_integrable [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t) :
    Integrable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hI := tb_bK_integrable_time h D ht ht0 (g := fun _ => 1) (k := fun _ => 1)
    continuous_const continuous_const (Mg := 1) (Mk := 1) (fun z => by simp) (fun z => by simp)
  have hJ := hI.swap.integral_prod_left
  refine hJ.congr (ae_of_all _ fun p => ?_)
  simp only [J_kernel, intervalIntegral.integral_of_le ht0, Set.uIoc_of_le ht0, mul_one,
    Function.comp_apply, Prod.swap_prod_mk]

/-- Time swap: `∫₀ᵗ ∬ bKernel_s k g = ∬ J_kernel k g` for bounded continuous `g, k`. -/
theorem tb_time_swap [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {g k : Phase → ℝ} (hg : Continuous g) (hk : Continuous k) {Mg Mk : ℝ}
    (hgM : ∀ z, |g z| ≤ Mg) (hkM : ∀ z, |k z| ≤ Mk) :
    ∫ s in (0 : ℝ)..t, (∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * k p.2 * g p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) =
      ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * k p.2 * g p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hI := tb_bK_integrable_time h D ht ht0 hg hk hgM hkM
  rw [intervalIntegral.integral_of_le ht0, ← Set.uIoc_of_le ht0, integral_integral_swap hI]
  congr 1
  ext p
  rw [J_kernel, intervalIntegral.integral_of_le ht0, ← Set.uIoc_of_le ht0, integral_mul_const,
    integral_mul_const]


/-- Integrability of the fixed-time symmetrised kernel against a bounded test function. -/
theorem tb_fix_integrable {K : Phase → Phase → ℝ} {C : ENNReal} (hC : C < ⊤)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hKm : Measurable (Function.uncurry K))
    (hrow : ∀ z, ∫⁻ z', ‖K z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    (hcol : ∀ z', ∫⁻ z, ‖K z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    {k g : Phase → ℝ} (hk : Measurable k) (hg : Measurable g) {Mk Mg : ℝ}
    (hkM : ∀ z, |k z| ≤ Mk) (hgM : ∀ z, |g z| ≤ Mg) :
    Integrable (fun p : Phase × Phase => (K p.1 p.2 + K p.2 p.1) * k p.2 * g p.1)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hm : Measurable (fun p : Phase × Phase => (K p.1 p.2 + K p.2 p.1) * k p.2 * g p.1) :=
    ((hKm.add (hKm.comp measurable_swap)).mul (hk.comp measurable_snd)).mul
      (hg.comp measurable_fst)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hc : ENNReal.ofReal Mk * ENNReal.ofReal Mg < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hA := tb_lint_row (μ := vlasovMeasure f 0) hKm hrow
  have hB := tb_lint_col (μ := vlasovMeasure f 0) hKm hcol
  have hA0 : AEMeasurable (fun p : Phase × Phase => ‖K p.1 p.2‖ₑ)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (Measurable.eNorm (f := fun p : Phase × Phase => K p.1 p.2) hKm).aemeasurable
  have h1 : C * vlasovMeasure f 0 Set.univ < ⊤ := ENNReal.mul_lt_top hC (measure_lt_top _ _)
  calc ∫⁻ p, ‖(K p.1 p.2 + K p.2 p.1) * k p.2 * g p.1‖ₑ ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        ≤ ∫⁻ p, ENNReal.ofReal Mk * ENNReal.ofReal Mg * (‖K p.1 p.2‖ₑ + ‖K p.2 p.1‖ₑ)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
        lintegral_mono fun p => tb_bK_bound (K := K) hkM hgM p.1 p.2
    _ = ENNReal.ofReal Mk * ENNReal.ofReal Mg * (∫⁻ p, ‖K p.1 p.2‖ₑ
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        + ∫⁻ p, ‖K p.2 p.1‖ₑ ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
        rw [lintegral_const_mul' _ _ hc.ne, lintegral_add_left' hA0]
    _ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg * (C * vlasovMeasure f 0 Set.univ +
          C * vlasovMeasure f 0 Set.univ) := by gcongr
    _ < ⊤ := ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2 ⟨h1, h1⟩)

/-- Left centring of the fixed-time kernel: `∬ B_s(z,z') g(z) = 0`. -/
theorem tb_centre_left [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {g : Phase → ℝ} (hg : Continuous g) {M : ℝ}
    (hgM : ∀ z, |g z| ≤ M) :
    ∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * g p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 := by
  obtain ⟨C, hCfin, hb⟩ := tb_schur_unif h D
  have hcen := D.kernel_centred s hs
  have hKm : Measurable (Function.uncurry (pulledBackKernel 2 f D.Φ s)) :=
    (D.kernel_schur s hs).measurable
  have hrow : ∀ z, ∫⁻ z', ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C :=
    fun z => (hb s hs z).1
  have hcol : ∀ z', ∫⁻ z, ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C :=
    fun z' => (hb s hs z').2 z'
  have hI := tb_fix_integrable (k := fun _ => 1) hCfin hKm hrow hcol measurable_const
    hg.measurable (Mk := 1) (Mg := M) (fun _ => by simp) hgM
  have hI' : Integrable (fun p : Phase × Phase =>
      (pulledBackKernel 2 f D.Φ s p.1 p.2 + pulledBackKernel 2 f D.Φ s p.2 p.1) * g p.1)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    simpa using hI
  show ∫ p, (pulledBackKernel 2 f D.Φ s p.1 p.2 + pulledBackKernel 2 f D.Φ s p.2 p.1) * g p.1
    ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0
  rw [integral_prod _ hI']
  have hx : ∀ x : Phase, ∫ y, (pulledBackKernel 2 f D.Φ s x y + pulledBackKernel 2 f D.Φ s y x) * g x
      ∂(vlasovMeasure f 0) = 0 := by
    intro x
    have h1 : Integrable (fun y => pulledBackKernel 2 f D.Φ s x y) (vlasovMeasure f 0) :=
      tb_slice_row hKm hrow (hCfin) x
    have h2 : Integrable (fun y => pulledBackKernel 2 f D.Φ s y x) (vlasovMeasure f 0) :=
      tb_slice_col hKm hcol (hCfin) x
    simp only [add_mul]
    rw [integral_add (h1.mul_const _) (h2.mul_const _), integral_mul_const, integral_mul_const,
      hcen.1 x, hcen.2 x]
    ring
  simp only [hx, integral_zero]

/-- Right centring of the fixed-time kernel: `∬ B_s(z,z') g(z') = 0`. -/
theorem tb_centre_right [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {g : Phase → ℝ} (hg : Continuous g) {M : ℝ}
    (hgM : ∀ z, |g z| ≤ M) :
    ∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * g p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 := by
  obtain ⟨C, hCfin, hb⟩ := tb_schur_unif h D
  have hcen := D.kernel_centred s hs
  have hKm : Measurable (Function.uncurry (pulledBackKernel 2 f D.Φ s)) :=
    (D.kernel_schur s hs).measurable
  have hrow : ∀ z, ∫⁻ z', ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C :=
    fun z => (hb s hs z).1
  have hcol : ∀ z', ∫⁻ z, ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C :=
    fun z' => (hb s hs z').2 z'
  have hI := tb_fix_integrable (k := g) (g := fun _ => 1) hCfin hKm hrow hcol
    hg.measurable measurable_const (Mk := M) (Mg := 1) hgM (fun _ => by simp)
  have hI' : Integrable (fun p : Phase × Phase =>
      (pulledBackKernel 2 f D.Φ s p.1 p.2 + pulledBackKernel 2 f D.Φ s p.2 p.1) * g p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    simpa using hI
  show ∫ p, (pulledBackKernel 2 f D.Φ s p.1 p.2 + pulledBackKernel 2 f D.Φ s p.2 p.1) * g p.2
    ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0
  rw [integral_prod_symm _ hI']
  have hy : ∀ y : Phase, ∫ x, (pulledBackKernel 2 f D.Φ s x y + pulledBackKernel 2 f D.Φ s y x) * g y
      ∂(vlasovMeasure f 0) = 0 := by
    intro y
    have h1 : Integrable (fun x => pulledBackKernel 2 f D.Φ s x y) (vlasovMeasure f 0) :=
      tb_slice_col hKm hcol hCfin y
    have h2 : Integrable (fun x => pulledBackKernel 2 f D.Φ s y x) (vlasovMeasure f 0) :=
      tb_slice_row hKm hrow hCfin y
    simp only [add_mul]
    rw [integral_add (h1.mul_const _) (h2.mul_const _), integral_mul_const, integral_mul_const,
      hcen.2 y, hcen.1 y]
    ring
  simp only [hy, integral_zero]

/-- The constant parts: `∬ J_kernel(z,z') φ(z) = 0`. -/
theorem tb_J_zero_left [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {φ : Phase → ℝ} (hφ : Continuous φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M) :
    ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * φ p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 := by
  have e := tb_time_swap h D ht ht0 (k := fun _ => 1) (g := φ) hφ continuous_const (Mg := M)
    (Mk := 1) hφM (fun _ => by simp)
  simp only [mul_one] at e
  rw [← e]
  have hz : ∀ s ∈ Set.uIcc 0 t, ∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * φ p.1
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    exact tb_centre_left h D ⟨hs.1, le_trans hs.2 ht.2⟩ hφ hφM
  have hz' : ∫ s in (0 : ℝ)..t, (∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * φ p.1
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) = ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr (fun s hs => hz s hs)
  rw [hz']
  simp

/-- The constant parts, second variable: `∬ J_kernel(z,z') φ(z') = 0`. -/
theorem tb_J_zero_right [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {φ : Phase → ℝ} (hφ : Continuous φ) {M : ℝ} (hφM : ∀ z, |φ z| ≤ M) :
    ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * φ p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 := by
  have e := tb_time_swap h D ht ht0 (k := φ) (g := fun _ => 1) continuous_const hφ (Mg := 1)
    (Mk := M) (fun _ => by simp) hφM
  simp only [mul_one] at e
  rw [← e]
  have hz : ∀ s ∈ Set.uIcc 0 t, ∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * φ p.2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    exact tb_centre_right h D ⟨hs.1, le_trans hs.2 ht.2⟩ hφ hφM
  have hz' : ∫ s in (0 : ℝ)..t, (∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * φ p.2
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) = ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr (fun s hs => hz s hs)
  rw [hz']
  simp

/-- Smooth bounded functions are continuous and bounded. -/
theorem tb_sb_props {φ : Phase → ℝ} (hφ : IsSmoothBounded φ) :
    Continuous φ ∧ ∃ M : ℝ, ∀ z, |φ z| ≤ M := by
  obtain ⟨C, _, hC⟩ := hφ.bounded
  exact ⟨hφ.contDiff.continuous, ⟨C, hC⟩⟩

/-- The `L²` class of a smooth bounded function is a.e. the function. -/
theorem tb_smooth_coe {μ : Measure Phase} [IsFiniteMeasure μ] {φ : Phase → ℝ}
    (hφ : IsSmoothBounded φ) : (smoothBoundedLp μ φ hφ : Phase → ℝ) =ᵐ[μ] φ := by
  unfold smoothBoundedLp
  exact (hφ.memLp (μ := μ)).coeFn_toLp

/-- Kernel form of the pairing with `J_t` on bounded continuous representatives. -/
theorem tb_lp_link [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {G K : Lp ℝ 2 (vlasovMeasure f 0)} {φ ψ : Phase → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) {Mφ Mψ : ℝ} (hφM : ∀ z, |φ z| ≤ Mφ)
    (hψM : ∀ z, |ψ z| ≤ Mψ)
    (hGφ : (G : Phase → ℝ) =ᵐ[vlasovMeasure f 0] φ) (hKψ : (K : Phase → ℝ) =ᵐ[vlasovMeasure f 0] ψ) :
    inner ℝ G (J_t D.Tfam t K) = ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * ψ p.2 * φ p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hsub : Set.uIcc 0 t ⊆ profileTimeInterval T := by
    rw [Set.uIcc_of_le ht0]
    exact fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have hIb : IntervalIntegrable (fun s => b_s D.Tfam s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    have hT : ContinuousOn D.Tfam (Set.uIcc 0 t) := D.T_continuous.mono hsub
    exact hT.add (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hT)
  have h1 : inner ℝ G (J_t D.Tfam t K) = ∫ s in (0 : ℝ)..t, inner ℝ G (b_s D.Tfam s K) := by
    have hc := ((innerSL ℝ G).comp
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 (vlasovMeasure f 0)) K)).intervalIntegral_comp_comm hIb
    simpa [J_t] using hc.symm
  have h2 : ∀ s ∈ Set.uIcc 0 t, inner ℝ G (b_s D.Tfam s K) =
      ∫ p, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 * ψ p.2 * φ p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    intro s hs
    rw [tb_inner_bs D (hsub hs) (D.kernel_schur s (hsub hs)) G K]
    apply integral_congr_ae
    have e1 : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        (K : Phase → ℝ) p.2 = ψ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hKψ
    have e2 : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        (G : Phase → ℝ) p.1 = φ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hGφ
    filter_upwards [e1, e2] with p hp1 hp2
    rw [hp1, hp2]
  rw [h1, intervalIntegral.integral_congr h2]
  exact tb_time_swap h D ht ht0 (g := φ) (k := ψ) hφ hψ hφM hψM

end RieszChaos
