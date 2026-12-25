module

public import RieszChaos.ProofsB.E3Grad.M5ShellMain
public import RieszChaos.ProofsB.E3Grad.M5LogBounds
public import RieszChaos.ProofsB.KernelHSNormFubini
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Differentiate an interval integral in the phase variable from pointwise
`HasFDerivAt` plus joint continuity and a uniform derivative bound. -/
lemma hasFDerivAt_intervalIntegral_z'
    {h : ℝ → Phase → ℝ} {t₀ t : ℝ} {z : Phase} {C : ℝ}
    (hh : Continuous fun p : ℝ × Phase => h p.1 p.2)
    (hdiff : ∀ s ∈ Set.uIcc t₀ t, ∀ w : Phase,
      HasFDerivAt (h s) (fderiv ℝ (h s) w) w)
    (hbdd : ∀ s ∈ Set.uIcc t₀ t, ∀ w : Phase,
      ‖fderiv ℝ (h s) w‖ ≤ C) :
    HasFDerivAt (fun z' : Phase => ∫ s in t₀..t, h s z')
      (∫ s in t₀..t, fderiv ℝ (h s) z) z := by
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (𝕜 := ℝ) (E := ℝ) (H := Phase)
    (F := fun x s => h s x)
    (F' := fun x s => fderiv ℝ (h s) x)
    (a := t₀) (b := t) (s := Set.univ) (x₀ := z)
    (bound := fun _ => C) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (hh.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact (hh.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  · have hmeas : Measurable (fun p : ℝ × Phase => fderiv ℝ (h p.1) p.2) :=
      measurable_fderiv_with_param (𝕜 := ℝ) hh
    exact (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards with s hs
    intro x _
    exact hbdd s (Set.uIoc_subset_uIcc hs) x
  · exact intervalIntegrable_const
  · filter_upwards with s hs
    intro x _
    exact hdiff s (Set.uIoc_subset_uIcc hs) x

/-- Pointwise bound on the first-variable derivative of a time-integrated
kernel in terms of a time-integrated scalar majorant. -/
lemma gradNormKernel_timeIntegratedKernel_le
    {h : ℝ → Phase → Phase → ℝ} {a b : ℝ} {G : ℝ → Phase → Phase → ℝ}
    (hab : a ≤ b)
    (hh : ∀ z', Continuous fun p : ℝ × Phase => h p.1 p.2 z')
    (hdiff : ∀ u ∈ Set.uIcc a b, ∀ z z' : Phase,
      HasFDerivAt (fun w : Phase => h u w z') (fderiv ℝ (fun w : Phase => h u w z') z) z)
    (hbdd : ∃ C : ℝ, ∀ u ∈ Set.uIcc a b, ∀ z z' : Phase,
      ‖fderiv ℝ (fun w : Phase => h u w z') z‖ ≤ C)
    (hG : ∀ u ∈ Set.uIcc a b, ∀ z z' : Phase,
      ‖fderiv ℝ (fun w : Phase => h u w z') z‖ ≤ G u z z')
    (hGint : ∀ z z' : Phase, IntervalIntegrable (fun u => G u z z') volume a b) :
    ∀ z z' : Phase,
      gradNormKernel (timeIntegratedKernel h a b) z z' ≤ ∫ u in a..b, G u z z' := by
  intro z z'
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := by
    have ha_mem : a ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact ⟨le_rfl, hab⟩
    exact le_trans (norm_nonneg _) (hC a ha_mem z z')
  have hder := hasFDerivAt_intervalIntegral_z' (h := fun u w => h u w z') (z := z) (C := C)
    (hh z')
    (fun u hu z0 => hdiff u hu z0 z')
    (fun u hu z0 => hC u hu z0 z')
  have hfun : (fun w : Phase => timeIntegratedKernel h a b w z') =
      fun w : Phase => ∫ u in a..b, h u w z' := rfl
  unfold gradNormKernel
  rw [hfun, hder.fderiv]
  have hmeasF : Measurable (fun u : ℝ => fderiv ℝ (fun w : Phase => h u w z') z) := by
    have hh' : Continuous (Function.uncurry (fun u : ℝ => fun w : Phase => h u w z')) := by
      change Continuous (fun p : ℝ × Phase => h p.1 p.2 z')
      exact hh z'
    have hm : Measurable (fun p : ℝ × Phase =>
        fderiv ℝ (fun w : Phase => h p.1 w z') p.2) :=
      measurable_fderiv_with_param (𝕜 := ℝ)
        (f := fun u : ℝ => fun w : Phase => h u w z') hh'
    exact hm.comp (measurable_id.prodMk measurable_const)
  have hintF : IntervalIntegrable (fun u => fderiv ℝ (fun w : Phase => h u w z') z) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound hmeasF.aestronglyMeasurable C ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    have huI : u ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact ⟨le_of_lt hu.1, hu.2⟩
    exact hC u huI z z'
  have hintFn : IntervalIntegrable (fun u => ‖fderiv ℝ (fun w : Phase => h u w z') z‖) volume a b :=
    hintF.norm
  calc ‖∫ u in a..b, fderiv ℝ (fun w : Phase => h u w z') z‖
      ≤ ∫ u in a..b, ‖fderiv ℝ (fun w : Phase => h u w z') z‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ u in a..b, G u z z' := by
        refine intervalIntegral.integral_mono_on hab hintFn (hGint z z') ?_
        intro u hu
        have huI : u ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]
          exact hu
        exact hG u huI z z'

set_option maxHeartbeats 790000 in
/-- Minkowski in time for nonnegative scalar kernels: if at each time `r` the
`L²(μ ⊗ μ)`-lintegral of `G r` is at most `H r ^ 2`, then the time-integrated
kernel has Hilbert--Schmidt norm at most `∫ H`. -/
lemma kernelHSNorm_timeIntegratedKernel_le_integral_norm
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {G : ℝ → Phase → Phase → ℝ} {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hGmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => G q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (hG0 : ∀ r z z', 0 ≤ G r z z')
    (hGpmeas : ∀ r ∈ Set.Icc a b, AEMeasurable (fun p : Phase × Phase => G r p.1 p.2) (μ.prod μ))
    (hHmeas : AEStronglyMeasurable H (volume.restrict (Set.uIoc a b)))
    (hH0 : ∀ r, 0 ≤ H r)
    (hHbdd : ∃ CH : ℝ, ∀ r ∈ Set.Icc a b, H r ≤ CH)
    (hGlint : ∀ r ∈ Set.Icc a b,
      ∫⁻ p : Phase × Phase, ENNReal.ofReal (G r p.1 p.2 ^ 2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (H r ^ 2)) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel G a b) ∧
      kernelHSNorm μ (timeIntegratedKernel G a b) ≤ ∫ r in a..b, H r := by
  classical
  set ν : Measure ℝ := volume.restrict (Set.uIoc a b) with hν
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρdef
  have hvol : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  haveI hfinν : IsFiniteMeasure ν := by
    constructor
    rw [hν, Measure.restrict_apply_univ, hvol, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨CH, hCH⟩ := hHbdd
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hCH0 : 0 ≤ CH := le_trans (hH0 a) (hCH a ha_mem)
  have hIcc_ae : ∀ᵐ r ∂ν, r ∈ Set.Icc a b := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a b) measurableSet_uIoc] with r hr
    rw [hvol] at hr
    exact ⟨le_of_lt hr.1, hr.2⟩
  let g : ℝ × ℝ → ℝ := fun s => H s.1 * H s.2
  have hg0 : ∀ s, 0 ≤ g s := fun s => mul_nonneg (hH0 s.1) (hH0 s.2)
  have hH1 : AEStronglyMeasurable (fun s : ℝ × ℝ => H s.1) (ν.prod ν) :=
    hHmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))
  have hH2 : AEStronglyMeasurable (fun s : ℝ × ℝ => H s.2) (ν.prod ν) :=
    hHmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))
  have hgmeas : AEStronglyMeasurable g (ν.prod ν) := hH1.mul hH2
  have hae_both : ∀ᵐ s ∂(ν.prod ν), s.1 ∈ Set.Icc a b ∧ s.2 ∈ Set.Icc a b := by
    have hset : MeasurableSet {s : ℝ × ℝ | s.1 ∈ Set.Icc a b ∧ s.2 ∈ Set.Icc a b} :=
      (measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_Icc.preimage measurable_snd)
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hset).2 ?_
    filter_upwards [hIcc_ae] with r hr
    filter_upwards [hIcc_ae] with r' hr'
    exact ⟨hr, hr'⟩
  have hgint : Integrable g (ν.prod ν) := by
    refine Integrable.of_bound hgmeas (CH * CH) ?_
    filter_upwards [hae_both] with s hs
    change ‖g s‖ ≤ CH * CH
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s)]
    exact mul_le_mul (hCH s.1 hs.1) (hCH s.2 hs.2) (hH0 s.2) hCH0
  have hbound : ∀ᵐ s ∂(ν.prod ν),
      ∫⁻ p : Phase × Phase, ‖G s.1 p.1 p.2 * G s.2 p.1 p.2‖ₑ ∂ρ ≤
        ENNReal.ofReal (g s) := by
    filter_upwards [hae_both] with s hs
    rcases hs with ⟨hr, hr'⟩
    have hCS := RieszChaos.ProofsB.lintegral_mul_le_sqrt (μ := ρ)
      (f := fun p : Phase × Phase => G s.1 p.1 p.2)
      (g := fun p : Phase × Phase => G s.2 p.1 p.2)
      (fun p => hG0 s.1 p.1 p.2) (fun p => hG0 s.2 p.1 p.2)
      (hGpmeas s.1 hr) (hGpmeas s.2 hr')
    have hsqrt1 : (∫⁻ p : Phase × Phase,
          ENNReal.ofReal (G s.1 p.1 p.2 ^ 2) ∂ρ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (H s.1) := by
      calc (∫⁻ p : Phase × Phase,
            ENNReal.ofReal (G s.1 p.1 p.2 ^ 2) ∂ρ) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (H s.1 ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (hGlint s.1 hr) (by norm_num)
        _ = ENNReal.ofReal (H s.1) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hH0 s.1) 2) (by norm_num)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hH0 s.1)]
            norm_num
    have hsqrt2 : (∫⁻ p : Phase × Phase,
          ENNReal.ofReal (G s.2 p.1 p.2 ^ 2) ∂ρ) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (H s.2) := by
      calc (∫⁻ p : Phase × Phase,
            ENNReal.ofReal (G s.2 p.1 p.2 ^ 2) ∂ρ) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (H s.2 ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (hGlint s.2 hr') (by norm_num)
        _ = ENNReal.ofReal (H s.2) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hH0 s.2) 2) (by norm_num)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hH0 s.2)]
            norm_num
    have hnorm_eq : (fun p : Phase × Phase =>
          ‖G s.1 p.1 p.2 * G s.2 p.1 p.2‖ₑ) =
        fun p : Phase × Phase => ENNReal.ofReal (G s.1 p.1 p.2 * G s.2 p.1 p.2) := by
      funext p
      have hprod0 : 0 ≤ G s.1 p.1 p.2 * G s.2 p.1 p.2 :=
        mul_nonneg (hG0 s.1 p.1 p.2) (hG0 s.2 p.1 p.2)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hprod0]
    rw [hnorm_eq]
    have hstep := hCS.trans (mul_le_mul' hsqrt1 hsqrt2)
    simpa [g, ENNReal.ofReal_mul (hH0 s.1)] using hstep
  obtain ⟨hK, hsq⟩ :=
    kernelHSNormSq_timeIntegratedKernel_le_of_lintegral_majorant (μ := μ)
      (hab := hab) (K := G) hGmeas hg0 hgint hbound
  have hH_int : IntervalIntegrable H volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound ?_ CH ?_
    · have hh : AEStronglyMeasurable H (volume.restrict (Set.uIoc a b)) := hHmeas
      rwa [hvol] at hh
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (hH0 r)]
      exact hCH r ⟨le_of_lt hr.1, hr.2⟩
  have hlin : ∀ r ∈ Set.Icc a b,
      ∫ r' in a..b, g (r, r') = H r * ∫ r' in a..b, H r' := by
    intro r hr
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul]
  have hdouble : ∫ r in a..b, ∫ r' in a..b, g (r, r') =
      (∫ r in a..b, H r) ^ 2 := by
    calc ∫ r in a..b, ∫ r' in a..b, g (r, r')
        = ∫ r in a..b, H r * (∫ r' in a..b, H r') := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          exact hlin r (by rwa [Set.uIcc_of_le hab] at hr)
      _ = (∫ r' in a..b, H r') * (∫ r in a..b, H r) := by
          rw [intervalIntegral.integral_mul_const]
      _ = (∫ r in a..b, H r) ^ 2 := by ring
  refine ⟨hK, ?_⟩
  unfold kernelHSNorm
  calc Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel G a b))
      ≤ Real.sqrt ((∫ r in a..b, H r) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc kernelHSNormSq μ (timeIntegratedKernel G a b)
            ≤ ∫ r in a..b, ∫ r' in a..b, g (r, r') := hsq
          _ = (∫ r in a..b, H r) ^ 2 := hdouble
    _ = ∫ r in a..b, H r := by
        rw [Real.sqrt_sq (intervalIntegral.integral_nonneg hab (fun r _ => hH0 r))]

set_option maxHeartbeats 790000 in
/-- Convert a pointwise majorant with `L²(μ ⊗ μ)`-lintegral bound into a
`gradL2` bound. -/
lemma gradL2_le_of_gradNormKernel_le_lintegral
    {μ : Measure Phase} [IsProbabilityMeasure μ] {Q : Phase → Phase → ℝ}
    {G : Phase × Phase → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ))
    (hle : ∀ p : Phase × Phase, gradNormKernel Q p.1 p.2 ≤ G p)
    (hG0 : ∀ p : Phase × Phase, 0 ≤ G p)
    (hGmeas : AEMeasurable (fun p : Phase × Phase => (G p) ^ 2) (μ.prod μ))
    (hGlint : ∫⁻ p : Phase × Phase, ENNReal.ofReal ((G p) ^ 2) ∂(μ.prod μ) ≤
      ENNReal.ofReal (B ^ 2)) :
    gradL2 μ Q ≤ B := by
  have hlint_le : ∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2) ∂(μ.prod μ) ≤
        ENNReal.ofReal (B ^ 2) := by
    refine (lintegral_mono fun p => ?_).trans hGlint
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : gradNormKernel Q p.1 p.2 ≤ G p := hle p
    have h2 : 0 ≤ gradNormKernel Q p.1 p.2 := norm_nonneg _
    exact pow_le_pow_left₀ h2 h1 2
  have hint : Integrable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ p : Phase × Phase,
        ‖(gradNormKernel Q p.1 p.2) ^ 2‖ₑ ∂(μ.prod μ) =
        ∫⁻ p : Phase × Phase,
          ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2) ∂(μ.prod μ) := by
      refine lintegral_congr fun p => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [h1]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hprod : ∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ) =
      ∫ z : Phase, ∫ z' : Phase, (gradNormKernel Q z z') ^ 2 ∂μ ∂μ := by
    rw [integral_prod _ hint]
  have hle_real : ∫ p : Phase × Phase, (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ) ≤
      B ^ 2 := by
    have heq := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun p => sq_nonneg (gradNormKernel Q p.1 p.2))
    have hle_enn : ENNReal.ofReal (∫ p : Phase × Phase,
        (gradNormKernel Q p.1 p.2) ^ 2 ∂(μ.prod μ)) ≤ ENNReal.ofReal (B ^ 2) := by
      rw [heq]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp hle_enn
  unfold gradL2
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hB0)
  rwa [← hprod]


/-- The derivative of the regularised kernel vanishes on the cutoff ball
`|y| ≤ R`. -/
lemma regKernel_fderiv_zero_of_norm_le (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∀ y : Pos, ‖y‖ ≤ R → fderiv ℝ (regularisedKernel 2 χ R) y = 0 := by
  intro y hy
  have hK := rk_regKernel_contDiff (α := 2) (by norm_num) hχ hR
  have hfcont : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) :=
    hK.continuous_fderiv one_ne_zero
  have hzero_lt : ∀ z : Pos, ‖z‖ < R → fderiv ℝ (regularisedKernel 2 χ R) z = 0 := by
    intro z hz
    have hopen : {y : Pos | ‖y‖ < R} ∈ 𝓝 z :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    have hev : regularisedKernel 2 χ R =ᶠ[𝓝 z] fun _ => (0 : Pos) := by
      filter_upwards [hopen] with w hw
      exact rk_regKernel_eq_zero_of_norm_le hχ hR hw.le
    rw [hev.fderiv_eq]
    simp
  have hy_cl : y ∈ closure {z : Pos | ‖z‖ < R} := by
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (1 / 2) (ε / (2 * (R + 1)))
      have hδpos : 0 < δ := by
        dsimp only [δ]
        exact lt_min (by norm_num) (by positivity)
      have hδlt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδle : δ ≤ ε / (2 * (R + 1)) := min_le_right _ _
      let z : Pos := (1 - δ) • y
      refine ⟨z, ?_, ?_⟩
      · rw [mem_setOf_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 1 - δ), heq]
        exact mul_lt_of_lt_one_left hR (by linarith)
      · have hdiff : z - y = (-δ) • y := by
          dsimp only [z]
          calc (1 - δ) • y - y = (1 - δ) • y - (1 : ℝ) • y := by rw [one_smul]
            _ = ((1 - δ) - 1) • y := (sub_smul (1 - δ) 1 y).symm
            _ = (-δ) • y := by congr 1; ring
        have hny : ‖y‖ = R := heq
        have hdiff' : y - z = δ • y := by
          rw [show y - z = -(z - y) by abel, hdiff]
          simp
        rw [dist_eq_norm, hdiff', norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hny]
        have hden : 0 < 2 * (R + 1) := by positivity
        have h1 : δ * R ≤ (ε / (2 * (R + 1))) * R :=
          mul_le_mul_of_nonneg_right hδle hR.le
        have h2 : (ε / (2 * (R + 1))) * R < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith [hε, hR]
        linarith
  have hclosed : IsClosed {z : Pos | fderiv ℝ (regularisedKernel 2 χ R) z = 0} :=
    isClosed_eq hfcont continuous_const
  exact hclosed.closure_subset_iff.mpr (by intro z hz; exact hzero_lt z hz) hy_cl



end RieszChaos.ProofsB.E3
