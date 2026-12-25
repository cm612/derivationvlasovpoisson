module

public import RieszChaos.ProofsB.E3Grad.M5ShellCore

public import RieszChaos.ProofsB.E3Grad.M5ShellBase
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

set_option maxHeartbeats 790000 in
/-- Linear-in-time (`Minkowski`) Hilbert--Schmidt bound for a time-integrated
kernel supported on shells `E s` of `μ ⊗ μ`-measure at most `CV * a ^ 3`. -/
lemma kernelHSNorm_timeIntegratedKernel_le_pointwise_shell
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {E : ℝ → Set (Phase × Phase)}
    {a0 b0 M a CV : ℝ}
    (hab : a0 ≤ b0) (hM : 0 ≤ M) (ha : 0 < a) (hCV : 0 ≤ CV)
    (hEmes : ∀ s ∈ Set.Icc a0 b0, MeasurableSet (E s))
    (hKbound : ∀ s ∈ Set.Icc a0 b0, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p)
    (hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ)))
    (hone : ∀ s ∈ Set.Icc a0 b0,
      (μ.prod μ) (E s) ≤ ENNReal.ofReal (CV * a ^ 3)) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel K a0 b0) ∧
      kernelHSNorm μ (timeIntegratedKernel K a0 b0) ≤
        M * Real.sqrt CV * a ^ (3 / 2 : ℝ) * (b0 - a0) := by
  classical
  set ν : Measure (Phase × Phase) := μ.prod μ with hν
  set ρ : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hρ
  have hvol : Set.uIoc a0 b0 = Set.Ioc a0 b0 := Set.uIoc_of_le hab
  have hvolfin : volume (Set.uIoc a0 b0) ≠ ⊤ := by
    rw [hvol, Real.volume_Ioc]; simp
  haveI hfinρ : IsFiniteMeasure ρ := by
    constructor
    rw [hρ, Measure.restrict_apply_univ, hvol, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hIvt : ∀ g : ℝ → ℝ, ∫ v in a0..b0, g v = ∫ v, g v ∂ρ := by
    intro g
    rw [intervalIntegral.integral_of_le hab]
    simp [hρ, hvol]
  have hΔ0 : 0 ≤ b0 - a0 := sub_nonneg.mpr hab
  have hK_abs : ∀ s ∈ Set.Icc a0 b0, ∀ p : Phase × Phase, |K s p.1 p.2| ≤ M := by
    intro s hs p
    have h := hKbound s hs p
    have hind : (E s).indicator (1 : Phase × Phase → ℝ) p ≤ 1 := by
      by_cases hp : p ∈ E s <;> simp [Set.indicator, hp]
    calc |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p := h
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hind hM
      _ = M := by ring
  have hae_time : ∀ᵐ q : ℝ × (Phase × Phase) ∂(ρ.prod ν), q.1 ∈ Set.Icc a0 b0 := by
    have hs : MeasurableSet {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc a0 b0} :=
      measurableSet_Icc.preimage measurable_fst
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0)
      measurableSet_uIoc] with s hs
    rw [hvol] at hs
    exact ae_of_all _ fun _ => ⟨le_of_lt hs.1, hs.2⟩
  let F : ℝ × (Phase × Phase) → ℝ := fun q => (K q.1 q.2.1 q.2.2) ^ 2
  have hKmeas' : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      (ρ.prod ν) := by simpa [hρ, hν] using hKmeas
  have hFmeas : AEStronglyMeasurable F (ρ.prod ν) := hKmeas'.pow 2
  have hFint : Integrable F (ρ.prod ν) := by
    refine Integrable.of_bound hFmeas (M ^ 2) ?_
    filter_upwards [hae_time] with q hq
    change ‖(K q.1 q.2.1 q.2.2) ^ 2‖ ≤ M ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK_abs q.1 hq q.2) 2
  let T : Phase × Phase → ℝ := fun p => ∫ v in a0..b0, K v p.1 p.2
  have hT_eq : ∀ p : Phase × Phase, T p = ∫ v, K v p.1 p.2 ∂ρ := by
    intro p; dsimp only [T]; exact hIvt (fun v => K v p.1 p.2)
  have hT_aem : AEStronglyMeasurable T ν := by
    have hsw : AEStronglyMeasurable (fun q : (Phase × Phase) × ℝ => K q.2 q.1.1 q.1.2)
        (ν.prod ρ) := by
      have h := hKmeas'.prod_swap
      simpa [Function.comp_def, Prod.swap] using h
    have hint_meas := hsw.integral_prod_right'
    have hcongr : T = fun p : Phase × Phase => ∫ v, K v p.1 p.2 ∂ρ := by
      funext p; exact hT_eq p
    rw [hcongr]
    exact hint_meas
  have hsection : ∀ᵐ p ∂ν, AEStronglyMeasurable (fun v : ℝ => K v p.1 p.2) ρ :=
    hKmeas'.prodMk_right
  have hT_sq_ae : ∀ᵐ p ∂ν,
      (T p) ^ 2 ≤ (b0 - a0) * ∫ v in a0..b0, (K v p.1 p.2) ^ 2 := by
    filter_upwards [hsection] with p hp
    have hp' : AEStronglyMeasurable (fun v : ℝ => K v p.1 p.2)
        (volume.restrict (Set.uIoc a0 b0)) := by simpa [hρ] using hp
    have hbound_ae : ∀ᵐ v ∂(volume.restrict (Set.uIoc a0 b0)), |K v p.1 p.2| ≤ M := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0)
        measurableSet_uIoc] with v hv
      rw [hvol] at hv
      exact hK_abs v ⟨le_of_lt hv.1, hv.2⟩ p
    have hsq := sq_intervalIntegral_le_of_aemeasurable hab hM hp' hbound_ae
    have hTp : T p = ∫ v in a0..b0, K v p.1 p.2 := rfl
    rw [hTp]
    exact hsq
  have hT_abs : ∀ p : Phase × Phase, |T p| ≤ M * (b0 - a0) := by
    intro p
    have hbd : ∀ v ∈ Set.uIoc a0 b0, ‖K v p.1 p.2‖ ≤ M := by
      intro v hv
      rw [hvol] at hv
      rw [Real.norm_eq_abs]
      exact hK_abs v ⟨le_of_lt hv.1, hv.2⟩ p
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a0) (b := b0) (C := M) (f := fun v => K v p.1 p.2) hbd
    rw [Real.norm_eq_abs] at h
    have habs : |b0 - a0| = b0 - a0 := abs_of_nonneg hΔ0
    rw [habs] at h
    simpa [T] using h
  have hT_aes : AEStronglyMeasurable (fun p : Phase × Phase => (T p) ^ 2) ν :=
    hT_aem.pow 2
  have hLHS_int : Integrable (fun p : Phase × Phase => (T p) ^ 2) ν := by
    refine Integrable.of_bound hT_aes ((M * (b0 - a0)) ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT_abs p) 2
  have hFsec_int : Integrable (fun p : Phase × Phase => ∫ v, F (v, p) ∂ρ) ν :=
    hFint.integral_prod_right
  have hRHS_int : Integrable (fun p : Phase × Phase =>
      (b0 - a0) * ∫ v in a0..b0, (K v p.1 p.2) ^ 2) ν := by
    have heq : (fun p : Phase × Phase => (b0 - a0) * ∫ v in a0..b0,
        (K v p.1 p.2) ^ 2) =
        fun p : Phase × Phase => (b0 - a0) * ∫ v, F (v, p) ∂ρ := by
      funext p
      rw [hIvt (fun v => (K v p.1 p.2) ^ 2)]
    rw [heq]
    exact hFsec_int.const_mul (b0 - a0)
  have hmain_le : ∫ p : Phase × Phase, (T p) ^ 2 ∂ν ≤
      ∫ p : Phase × Phase,
        ((b0 - a0) * ∫ v in a0..b0, (K v p.1 p.2) ^ 2) ∂ν :=
    integral_mono_ae hLHS_int hRHS_int hT_sq_ae
  have hprod_eq := integral_prod F hFint
  have hprod_symm := integral_prod_symm F hFint
  have hiter_eq : ∫ p : Phase × Phase, (∫ v, F (v, p) ∂ρ) ∂ν =
      ∫ v, (∫ p : Phase × Phase, F (v, p) ∂ν) ∂ρ := by
    calc ∫ p : Phase × Phase, (∫ v, F (v, p) ∂ρ) ∂ν
        = ∫ q : ℝ × (Phase × Phase), F q ∂(ρ.prod ν) := by
          simpa [Prod.fst, Prod.snd] using hprod_symm.symm
      _ = ∫ v, (∫ p : Phase × Phase, F (v, p) ∂ν) ∂ρ := by
          simpa [Prod.fst, Prod.snd] using hprod_eq
  have hinner_int : Integrable (fun v : ℝ => ∫ p : Phase × Phase, F (v, p) ∂ν) ρ :=
    hFint.integral_prod_left
  have hinner_bound_ae : ∀ᵐ v ∂ρ,
      ∫ p : Phase × Phase, F (v, p) ∂ν ≤ M ^ 2 * (CV * a ^ 3) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0)
      measurableSet_uIoc, hKmeas'.prodMk_left] with v hv hsec
    rw [hvol] at hv
    have hvIcc : v ∈ Set.Icc a0 b0 := ⟨le_of_lt hv.1, hv.2⟩
    have hSmeas : MeasurableSet (E v) := hEmes v hvIcc
    have hpt : ∀ p : Phase × Phase, F (v, p) ≤
        M ^ 2 * (E v).indicator (1 : Phase × Phase → ℝ) p := by
      intro p
      dsimp only [F]
      by_cases hp : p ∈ E v
      · rw [Set.indicator_of_mem hp]
        simp only [Pi.one_apply, mul_one]
        have hb := hK_abs v hvIcc p
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      · rw [Set.indicator_of_notMem hp, mul_zero]
        have hb := hKbound v hvIcc p
        rw [Set.indicator_of_notMem hp] at hb
        have hzero : |K v p.1 p.2| ≤ 0 := by simpa using hb
        have hK0 : K v p.1 p.2 = 0 := abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
        rw [hK0]; norm_num
    have hint1 : Integrable (fun p : Phase × Phase => F (v, p)) ν := by
      refine Integrable.of_bound (hsec.pow 2) (M ^ 2) ?_
      filter_upwards with p
      change ‖(K v p.1 p.2) ^ 2‖ ≤ M ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_abs v hvIcc p) 2
    have hmeas_ind : AEStronglyMeasurable
        (fun p : Phase × Phase => M ^ 2 * (E v).indicator (1 : Phase × Phase → ℝ) p) ν :=
      (measurable_const.mul (measurable_const.indicator hSmeas)).aestronglyMeasurable
    have hint2 : Integrable
        (fun p : Phase × Phase => M ^ 2 * (E v).indicator (1 : Phase × Phase → ℝ) p) ν := by
      refine Integrable.of_bound hmeas_ind (M ^ 2) ?_
      filter_upwards with p
      have hind0 : 0 ≤ (E v).indicator (1 : Phase × Phase → ℝ) p := by
        by_cases hp : p ∈ E v <;> simp [Set.indicator, hp]
      have hind1 : (E v).indicator (1 : Phase × Phase → ℝ) p ≤ 1 := by
        by_cases hp : p ∈ E v <;> simp [Set.indicator, hp]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg M) hind0)]
      nlinarith [sq_nonneg M]
    have hmono := integral_mono hint1 hint2 hpt
    refine hmono.trans ?_
    have hIndInt : ∫ p : Phase × Phase, (E v).indicator (1 : Phase × Phase → ℝ) p ∂ν =
        ν.real (E v) := integral_indicator_one hSmeas
    rw [integral_const_mul]
    have hreal : ν.real (E v) ≤ CV * a ^ 3 := by
      rw [Measure.real]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (by simpa [hν] using hone v hvIcc)
      rwa [ENNReal.toReal_ofReal (mul_nonneg hCV (pow_nonneg ha.le 3))] at h1
    calc M ^ 2 * ∫ p : Phase × Phase, (E v).indicator (1 : Phase × Phase → ℝ) p ∂ν
        = M ^ 2 * ν.real (E v) := by rw [hIndInt]
      _ ≤ M ^ 2 * (CV * a ^ 3) := by gcongr
  have hconst_int_ρ : ∫ v : ℝ, (M ^ 2 * (CV * a ^ 3)) ∂ρ =
      (b0 - a0) * (M ^ 2 * (CV * a ^ 3)) := by
    rw [integral_const, smul_eq_mul, Measure.real, hρ,
      Measure.restrict_apply_univ, hvol, Real.volume_Ioc,
      ENNReal.toReal_ofReal hΔ0]
  have hinner_le_ρ :
      ∫ v : ℝ, (∫ p : Phase × Phase, F (v, p) ∂ν) ∂ρ ≤
        (b0 - a0) * (M ^ 2 * (CV * a ^ 3)) := by
    calc ∫ v : ℝ, (∫ p : Phase × Phase, F (v, p) ∂ν) ∂ρ
        ≤ ∫ v : ℝ, (M ^ 2 * (CV * a ^ 3)) ∂ρ :=
          integral_mono_ae hinner_int (integrable_const _) hinner_bound_ae
      _ = (b0 - a0) * (M ^ 2 * (CV * a ^ 3)) := hconst_int_ρ
  have hmain_eq : ∫ p : Phase × Phase,
        ((b0 - a0) * ∫ v in a0..b0, (K v p.1 p.2) ^ 2) ∂ν =
      (b0 - a0) * ∫ v : ℝ, (∫ p : Phase × Phase, F (v, p) ∂ν) ∂ρ := by
    rw [integral_const_mul]
    congr 1
    have hcongr : (fun p : Phase × Phase =>
        ∫ v in a0..b0, (K v p.1 p.2) ^ 2) =
        fun p : Phase × Phase => ∫ v : ℝ, F (v, p) ∂ρ := by
      funext p
      rw [hIvt (fun v => (K v p.1 p.2) ^ 2)]
    rw [hcongr, hiter_eq]
  have hfinal_sq : ∫ p : Phase × Phase, (T p) ^ 2 ∂ν ≤
      (M * Real.sqrt CV * a ^ (3 / 2 : ℝ) * (b0 - a0)) ^ 2 := by
    refine hmain_le.trans ?_
    rw [hmain_eq]
    calc (b0 - a0) * ∫ v : ℝ, (∫ p : Phase × Phase, F (v, p) ∂ν) ∂ρ
        ≤ (b0 - a0) * ((b0 - a0) * (M ^ 2 * (CV * a ^ 3))) :=
          mul_le_mul_of_nonneg_left hinner_le_ρ hΔ0
      _ = (M * Real.sqrt CV * a ^ (3 / 2 : ℝ) * (b0 - a0)) ^ 2 := by
          have hsqCV : (Real.sqrt CV) ^ 2 = CV := Real.sq_sqrt hCV
          have hpow : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
            rw [← Real.rpow_natCast (a ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ha.le]
            have h32 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 3 := by norm_num
            rw [h32, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [show (M * Real.sqrt CV * a ^ (3 / 2 : ℝ) * (b0 - a0)) ^ 2 =
            M ^ 2 * (Real.sqrt CV) ^ 2 * (a ^ (3 / 2 : ℝ)) ^ 2 * (b0 - a0) ^ 2 by ring]
          rw [hsqCV, hpow]
          ring
  have hksq : kernelHSNormSq μ (timeIntegratedKernel K a0 b0) =
      ∫ p : Phase × Phase, (T p) ^ 2 ∂ν := by
    unfold kernelHSNormSq
    rw [hν]
    rfl
  have hT_mem : MemLp T 2 ν := by
    refine MemLp.of_bound hT_aem (M * (b0 - a0)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact hT_abs p
  constructor
  · show MemLp (Function.uncurry (timeIntegratedKernel K a0 b0)) 2 (μ.prod μ)
    rw [← hν]
    have hfun : Function.uncurry (timeIntegratedKernel K a0 b0) = T := by
      funext p
      rfl
    rwa [hfun]
  · unfold kernelHSNorm
    rw [hksq]
    calc Real.sqrt (∫ p : Phase × Phase, (T p) ^ 2 ∂ν)
        ≤ Real.sqrt ((M * Real.sqrt CV * a ^ (3 / 2 : ℝ) * (b0 - a0)) ^ 2) :=
          Real.sqrt_le_sqrt hfinal_sq
      _ = M * Real.sqrt CV * a ^ (3 / 2 : ℝ) * (b0 - a0) :=
          Real.sqrt_sq (by positivity)


lemma timeIntegratedKernel_shift_eq (K : ℝ → Phase → Phase → ℝ) (a0 Δ : ℝ) :
    timeIntegratedKernel (fun t z z' => K (a0 + t) z z') 0 Δ =
      timeIntegratedKernel K a0 (a0 + Δ) := by
  funext z z'
  unfold timeIntegratedKernel
  have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Δ)
    (f := fun x : ℝ => K x z z') a0
  simpa [add_comm, add_left_comm, add_assoc] using h

end RieszChaos.ProofsB.E3
