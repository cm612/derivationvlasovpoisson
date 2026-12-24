module

public import RieszChaos.ProofsB.TimeIntegralKernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fubini expansion of the Hilbert--Schmidt norm of a time-integrated kernel

For a kernel family `K : ℝ → Phase → Phase → ℝ` on a time interval `[a,b]`,
let `J = timeIntegratedKernel K a b`, i.e. `J(x,y) = ∫_a^b K_r(x,y) dr`.

The main result of this file is the joint-integrability/Fubini identity

  `kernelHSNormSq μ J`
    `= ∫_a^b ∫_a^b ∫∫ K_r(x,y) K_{r'}(x,y) dμ(x)dμ(y) dr dr'`

valid without any fixed-time `L²` assumption on `K_r` (so it applies in the
subcritical range where single-time kernels are not Hilbert--Schmidt).  The
hypothesis is integrability of the two-time product
`(r,r',x,y) ↦ K_r(x,y) K_{r'}(x,y)` together with joint a.e. measurability
of `K` on `[a,b] × (Phase × Phase)`.

This is the bridge from the two-time visit estimate of TeX `eq:visits`
(bounding the double time integral) to the Hilbert--Schmidt kernel norm of
the time integral (TeX `eq:primitive`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Kernel of the two-time product on `(ℝ × ℝ) × (Phase × Phase)`. -/
abbrev timePairKernelProduct (K : ℝ → Phase → Phase → ℝ) :
    (ℝ × ℝ) × (Phase × Phase) → ℝ :=
  fun q => K q.1.1 q.2.1 q.2.2 * K q.1.2 q.2.1 q.2.2

/-- Absolute-value version of the two-time kernel product. -/
abbrev timePairKernelAbsProduct (K : ℝ → Phase → Phase → ℝ) :
    (ℝ × ℝ) × (Phase × Phase) → ℝ :=
  fun q => |K q.1.1 q.2.1 q.2.2 * K q.1.2 q.2.1 q.2.2|

variable {μ : Measure Phase} [SFinite μ]

/-- Joint a.e. strong measurability of the two-time kernel product, derived
from joint a.e. strong measurability of `K` on `time × (Phase × Phase)`. -/
lemma aeStronglyMeasurable_timePairKernelProduct
    {a b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ))) :
    AEStronglyMeasurable (timePairKernelProduct K)
      (((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b))).prod (μ.prod μ)) := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  let ρ : Measure (Phase × Phase) := μ.prod μ
  have hq1 : QuasiMeasurePreserving
      (Prod.map (Prod.fst : ℝ × ℝ → ℝ) (id : (Phase × Phase) → Phase × Phase))
      ((ν.prod ν).prod ρ) (ν.prod ρ) :=
    QuasiMeasurePreserving.prodMap
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))
      (QuasiMeasurePreserving.id ρ)
  have hq2 : QuasiMeasurePreserving
      (Prod.map (Prod.snd : ℝ × ℝ → ℝ) (id : (Phase × Phase) → Phase × Phase))
      ((ν.prod ν).prod ρ) (ν.prod ρ) :=
    QuasiMeasurePreserving.prodMap
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))
      (QuasiMeasurePreserving.id ρ)
  have h1 : AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × (Phase × Phase) => K q.1.1 q.2.1 q.2.2)
      ((ν.prod ν).prod ρ) :=
    hmeas.comp_quasiMeasurePreserving hq1
  have h2 : AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × (Phase × Phase) => K q.1.2 q.2.1 q.2.2)
      ((ν.prod ν).prod ρ) :=
    hmeas.comp_quasiMeasurePreserving hq2
  have hmul := h1.mul h2
  have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) => K q.1.1 q.2.1 q.2.2) *
      (fun q : (ℝ × ℝ) × (Phase × Phase) => K q.1.2 q.2.1 q.2.2)) =
      (fun q : (ℝ × ℝ) × (Phase × Phase) =>
        K q.1.1 q.2.1 q.2.2 * K q.1.2 q.2.1 q.2.2) := by
    funext q; rfl
  rw [hfun] at hmul
  simpa only [ν, ρ] using hmul

/-- Joint integrability of the two-time product implies that the pointwise
time integral `timeIntegratedKernel K a b` is a Hilbert--Schmidt kernel, and
its squared Hilbert--Schmidt norm is the double time integral of the
two-time kernel correlations. -/
theorem kernelHSNormSq_timeIntegratedKernel_eq
    {a b : ℝ} (hab : a ≤ b) {K : ℝ → Phase → Phase → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (hprod : Integrable (timePairKernelProduct K)
      (((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b))).prod (μ.prod μ))) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel K a b) ∧
      kernelHSNormSq μ (timeIntegratedKernel K a b) =
        ∫ r in a..b, ∫ r' in a..b,
          ∫ p : Phase × Phase, K r p.1 p.2 * K r' p.1 p.2 ∂(μ.prod μ) := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  let ρ : Measure (Phase × Phase) := μ.prod μ
  let J : Phase → Phase → ℝ := timeIntegratedKernel K a b
  let F : (ℝ × ℝ) × (Phase × Phase) → ℝ := timePairKernelProduct K
  -- Step 0: rewrite `J` as the `ν`-integral of the kernel
  have hJfun : Function.uncurry J = fun p : Phase × Phase => ∫ r : ℝ, K r p.1 p.2 ∂ν := by
    funext p
    simp only [J, Function.uncurry, timeIntegratedKernel]
    rw [intervalIntegral.integral_of_le hab, ← Set.uIoc_of_le hab]
  -- Step 1: a.e. strong measurability of `J`
  have hmeas_swap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => K q.2 q.1.1 q.1.2) (ρ.prod ν) := by
    have h : AEStronglyMeasurable
        ((fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) ∘ Prod.swap) (ρ.prod ν) :=
      hmeas.comp_measurePreserving
        (Measure.measurePreserving_swap (μ := ρ) (ν := ν))
    simpa [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h
  have hJmeas : AEStronglyMeasurable (Function.uncurry J) ρ := by
    rw [hJfun]
    exact hmeas_swap.integral_prod_right'
  -- Step 2: pointwise square identity `(J p)^2 = ∫ s, F (s,p) ∂(ν × ν)`
  have hsquare : ∀ p : Phase × Phase, (J p.1 p.2) ^ 2 =
      ∫ s : ℝ × ℝ, F (s, p) ∂(ν.prod ν) := by
    intro p
    have hνν : ν.prod ν =
        (volume.prod volume).restrict (Set.uIoc a b ×ˢ Set.uIoc a b) := by
      simp only [ν, Measure.prod_restrict]
    have hprod_mul := setIntegral_prod_mul (μ := volume) (ν := volume)
      (f := fun r : ℝ => K r p.1 p.2) (g := fun r : ℝ => K r p.1 p.2)
      (s := Set.uIoc a b) (t := Set.uIoc a b)
    rw [hνν]
    have h1 : (∫ r in Set.uIoc a b, K r p.1 p.2) = J p.1 p.2 := by
      simp only [J, timeIntegratedKernel]
      rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
    have h2 : (∫ s : ℝ × ℝ in Set.uIoc a b ×ˢ Set.uIoc a b,
        F (s, p) ∂(volume.prod volume)) =
        (∫ r in Set.uIoc a b, K r p.1 p.2) *
          ∫ r' in Set.uIoc a b, K r' p.1 p.2 := by
      simpa only [F, timePairKernelProduct] using hprod_mul
    rw [h2, h1]
    ring
  -- Step 3: integrability of the square and `MemLp`
  have hIntSq : Integrable (fun p : Phase × Phase => (J p.1 p.2) ^ 2) ρ := by
    have h1 : Integrable (fun p : Phase × Phase =>
        ∫ s : ℝ × ℝ, F (s, p) ∂(ν.prod ν)) ρ :=
      hprod.integral_prod_right
    exact h1.congr (Filter.Eventually.of_forall fun p => (hsquare p).symm)
  have hMemLp : MemLp (Function.uncurry J) 2 ρ :=
    (memLp_two_iff_integrable_sq hJmeas).2 (by simpa only [Function.uncurry] using hIntSq)
  refine ⟨by simpa only [IsHilbertSchmidtKernel, ρ] using hMemLp, ?_⟩
  -- Step 4: Fubini
  have hnorm : kernelHSNormSq μ J = ∫ p : Phase × Phase, (J p.1 p.2) ^ 2 ∂ρ := rfl
  rw [hnorm]
  have h1 : ∫ p : Phase × Phase, (J p.1 p.2) ^ 2 ∂ρ =
      ∫ p : Phase × Phase, (∫ s : ℝ × ℝ, F (s, p) ∂(ν.prod ν)) ∂ρ :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => hsquare p)
  rw [h1]
  have h2 : ∫ p : Phase × Phase, (∫ s : ℝ × ℝ, F (s, p) ∂(ν.prod ν)) ∂ρ =
      ∫ q : (ℝ × ℝ) × (Phase × Phase), F q ∂((ν.prod ν).prod ρ) :=
    (integral_prod_symm F hprod).symm
  rw [h2]
  have h3 : ∫ q : (ℝ × ℝ) × (Phase × Phase), F q ∂((ν.prod ν).prod ρ) =
      ∫ s : ℝ × ℝ, (∫ p : Phase × Phase, F (s, p) ∂ρ) ∂(ν.prod ν) :=
    integral_prod F hprod
  rw [h3]
  have hIntG : Integrable (fun s : ℝ × ℝ => ∫ p : Phase × Phase, F (s, p) ∂ρ)
      (ν.prod ν) :=
    hprod.integral_prod_left
  have h4 : ∫ s : ℝ × ℝ, (∫ p : Phase × Phase, F (s, p) ∂ρ) ∂(ν.prod ν) =
      ∫ r : ℝ, ∫ r' : ℝ, (∫ p : Phase × Phase, F ((r, r'), p) ∂ρ) ∂ν ∂ν :=
    integral_prod (fun s : ℝ × ℝ => ∫ p : Phase × Phase, F (s, p) ∂ρ) hIntG
  rw [h4]
  -- Step 5: convert the `ν = volume.restrict (uIoc a b)` integrals to interval integrals
  have h5 : ∀ (g : ℝ → ℝ),
      (∫ r : ℝ, g r ∂ν) = ∫ r in a..b, g r := by
    intro g
    simp only [ν]
    rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
  calc ∫ r : ℝ, ∫ r' : ℝ, (∫ p : Phase × Phase, F ((r, r'), p) ∂ρ) ∂ν ∂ν
      = ∫ r in a..b, ∫ r' in a..b,
          (∫ p : Phase × Phase, F ((r, r'), p) ∂ρ) := by
        rw [h5 (fun r => ∫ r' : ℝ, (∫ p : Phase × Phase, F ((r, r'), p) ∂ρ) ∂ν)]
        refine intervalIntegral.integral_congr (fun r _ => ?_)
        exact h5 (fun r' => ∫ p : Phase × Phase, F ((r, r'), p) ∂ρ)
    _ = ∫ r in a..b, ∫ r' in a..b,
          ∫ p : Phase × Phase, K r p.1 p.2 * K r' p.1 p.2 ∂(μ.prod μ) := by
        rfl

/-- Fubini for a function on the product of two restricted `uIoc` intervals,
in interval-integral notation. -/
lemma integral_prod_restrict_uIoc_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {H : ℝ × ℝ → E}
    (hH : Integrable H (((volume.restrict (Set.uIoc a b)).prod
      (volume.restrict (Set.uIoc a b))))) :
    (∫ s : ℝ × ℝ, H s ∂((volume.restrict (Set.uIoc a b)).prod
      (volume.restrict (Set.uIoc a b)))) =
      ∫ r in a..b, ∫ r' in a..b, H (r, r') := by
  have h1 : (∫ s : ℝ × ℝ, H s ∂((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b)))) =
      ∫ r : ℝ, ∫ r' : ℝ, H (r, r') ∂(volume.restrict (Set.uIoc a b))
        ∂(volume.restrict (Set.uIoc a b)) :=
    integral_prod H hH
  rw [h1]
  have hconv : ∀ (g : ℝ → E),
      (∫ r : ℝ, g r ∂(volume.restrict (Set.uIoc a b))) = ∫ r in a..b, g r := by
    intro g
    rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
  rw [hconv (fun r => ∫ r' : ℝ, H (r, r') ∂(volume.restrict (Set.uIoc a b)))]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  exact hconv (fun r' => H (r, r'))

/-- Bound version: the squared Hilbert--Schmidt norm of the time-integrated
kernel is bounded by the double time integral of the absolute two-time kernel
correlations. -/
theorem kernelHSNormSq_timeIntegratedKernel_le
    {a b : ℝ} (hab : a ≤ b) {K : ℝ → Phase → Phase → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (habs : Integrable (timePairKernelAbsProduct K)
      (((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b))).prod (μ.prod μ))) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel K a b) ∧
      kernelHSNormSq μ (timeIntegratedKernel K a b) ≤
        ∫ r in a..b, ∫ r' in a..b,
          ∫ p : Phase × Phase, |K r p.1 p.2 * K r' p.1 p.2| ∂(μ.prod μ) := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  let ρ : Measure (Phase × Phase) := μ.prod μ
  let F : (ℝ × ℝ) × (Phase × Phase) → ℝ := timePairKernelProduct K
  let G : (ℝ × ℝ) × (Phase × Phase) → ℝ := timePairKernelAbsProduct K
  have habs' : Integrable G ((ν.prod ν).prod ρ) := by
    simpa only [G, ν, ρ] using habs
  have hFmeas : AEStronglyMeasurable F ((ν.prod ν).prod ρ) := by
    simpa only [F, ν, ρ] using aeStronglyMeasurable_timePairKernelProduct (μ := μ) hmeas
  have hprod : Integrable F ((ν.prod ν).prod ρ) := by
    refine ⟨hFmeas, ?_⟩
    have hfin : HasFiniteIntegral G ((ν.prod ν).prod ρ) := habs'.2
    refine hfin.congr' ?_
    filter_upwards with q
    simp only [F, G, timePairKernelProduct, timePairKernelAbsProduct, Real.norm_eq_abs,
      abs_abs]
  obtain ⟨hK, heq⟩ := kernelHSNormSq_timeIntegratedKernel_eq hab hmeas (K := K) hprod
  refine ⟨hK, ?_⟩
  rw [heq]
  have hIntF_left : Integrable (fun s : ℝ × ℝ => ∫ p : Phase × Phase,
      F (s, p) ∂ρ) (ν.prod ν) := hprod.integral_prod_left
  have hIntG_left : Integrable (fun s : ℝ × ℝ => ∫ p : Phase × Phase,
      G (s, p) ∂ρ) (ν.prod ν) := habs'.integral_prod_left
  have hae : (fun s : ℝ × ℝ => ∫ p : Phase × Phase, F (s, p) ∂ρ) ≤ᵐ[ν.prod ν]
      (fun s : ℝ × ℝ => ∫ p : Phase × Phase, G (s, p) ∂ρ) := by
    filter_upwards [hprod.prod_right_ae, habs'.prod_right_ae] with s hFs hGs
    refine integral_mono hFs hGs (fun p => ?_)
    simp only [F, G, timePairKernelProduct, timePairKernelAbsProduct]
    exact le_abs_self _
  have houter : (∫ s : ℝ × ℝ, (∫ p : Phase × Phase, F (s, p) ∂ρ) ∂(ν.prod ν)) ≤
      ∫ s : ℝ × ℝ, (∫ p : Phase × Phase, G (s, p) ∂ρ) ∂(ν.prod ν) :=
    integral_mono_ae hIntF_left hIntG_left hae
  have hFubiniF := integral_prod_restrict_uIoc_eq_intervalIntegral hab hIntF_left
  have hFubiniG := integral_prod_restrict_uIoc_eq_intervalIntegral hab hIntG_left
  have hνρ : (ν.prod ν) = (volume.restrict (Set.uIoc a b)).prod
      (volume.restrict (Set.uIoc a b)) := rfl
  rw [← hFubiniF, ← hFubiniG]
  exact houter

/-- Majorant version: if the `μ ⊗ μ`-lintegral of the absolute two-time kernel
product at times `(r,r')` is a.e. bounded by an integrable function `g(r,r')`,
then the time-integrated kernel is Hilbert--Schmidt and its squared
Hilbert--Schmidt norm is bounded by the double time integral of `g`. -/
theorem kernelHSNormSq_timeIntegratedKernel_le_of_lintegral_majorant
    {a b : ℝ} (hab : a ≤ b) {K : ℝ → Phase → Phase → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    {g : ℝ × ℝ → ℝ}
    (hg0 : ∀ s, 0 ≤ g s)
    (hgint : Integrable g
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc a b))))
    (hbound : ∀ᵐ s ∂((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b))),
      ∫⁻ p : Phase × Phase, ‖K s.1 p.1 p.2 * K s.2 p.1 p.2‖ₑ ∂(μ.prod μ) ≤
        ENNReal.ofReal (g s)) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel K a b) ∧
      kernelHSNormSq μ (timeIntegratedKernel K a b) ≤
        ∫ r in a..b, ∫ r' in a..b, g (r, r') := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  let ρ : Measure (Phase × Phase) := μ.prod μ
  let G : (ℝ × ℝ) × (Phase × Phase) → ℝ :=
    fun q => ‖K q.1.1 q.2.1 q.2.2 * K q.1.2 q.2.1 q.2.2‖
  have hGmeas : AEStronglyMeasurable G ((ν.prod ν).prod ρ) := by
    have hm := aeStronglyMeasurable_timePairKernelProduct (μ := μ) hmeas
    have hnorm := hm.norm
    simpa only [G, timePairKernelProduct, ν, ρ] using hnorm
  have hGint : Integrable G ((ν.prod ν).prod ρ) := by
    refine ⟨hGmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hGe : AEMeasurable (fun q : (ℝ × ℝ) × (Phase × Phase) => ‖G q‖ₑ)
        ((ν.prod ν).prod ρ) := hGmeas.eNorm
    rw [lintegral_prod (fun q : (ℝ × ℝ) × (Phase × Phase) => ‖G q‖ₑ) hGe]
    have hmono : ∀ᵐ s ∂(ν.prod ν),
        (∫⁻ p : Phase × Phase, ‖G (s, p)‖ₑ ∂ρ) ≤ ENNReal.ofReal (g s) := by
      filter_upwards [hbound] with s hs
      simpa only [G, Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs, abs_abs] using hs
    calc ∫⁻ s : ℝ × ℝ, ∫⁻ p : Phase × Phase, ‖G (s, p)‖ₑ ∂ρ ∂(ν.prod ν)
        ≤ ∫⁻ s : ℝ × ℝ, ENNReal.ofReal (g s) ∂(ν.prod ν) :=
          lintegral_mono_ae hmono
      _ = ENNReal.ofReal (∫ s : ℝ × ℝ, g s ∂(ν.prod ν)) :=
          (ofReal_integral_eq_lintegral_ofReal hgint (Filter.Eventually.of_forall hg0)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have habs : Integrable (timePairKernelAbsProduct K) ((ν.prod ν).prod ρ) := by
    have hEq : timePairKernelAbsProduct K = G := by
      funext q
      simp only [G, timePairKernelAbsProduct, Real.norm_eq_abs]
    rw [hEq]
    exact hGint
  have habs_orig : Integrable (timePairKernelAbsProduct K)
      (((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b))).prod (μ.prod μ)) := by
    simpa only [ν, ρ] using habs
  obtain ⟨hK, hle⟩ := kernelHSNormSq_timeIntegratedKernel_le hab hmeas (K := K) habs_orig
  refine ⟨hK, ?_⟩
  refine hle.trans ?_
  -- compare the absolute-value integrals with the majorant `g`
  let H : ℝ × ℝ → ℝ := fun s =>
    ∫ p : Phase × Phase, |K s.1 p.1 p.2 * K s.2 p.1 p.2| ∂ρ
  have hH_int : Integrable H (ν.prod ν) := by
    have h1 : Integrable (fun s : ℝ × ℝ => ∫ p : Phase × Phase, G (s, p) ∂ρ) (ν.prod ν) :=
      hGint.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)).symm
    simp only [G, Real.norm_eq_abs]
  have hH_bound : H ≤ᵐ[ν.prod ν] g := by
    filter_upwards [hbound, hGmeas.prodMk_left] with s hs hsec
    have hnonneg : 0 ≤ᵐ[ρ] fun p : Phase × Phase =>
        |K s.1 p.1 p.2 * K s.2 p.1 p.2| :=
      Filter.Eventually.of_forall fun p => abs_nonneg _
    have hsec' : AEStronglyMeasurable
        (fun p : Phase × Phase => |K s.1 p.1 p.2 * K s.2 p.1 p.2|) ρ := by
      simpa only [G, Real.norm_eq_abs] using hsec
    have hreal : H s = (∫⁻ p : Phase × Phase,
        ‖K s.1 p.1 p.2 * K s.2 p.1 p.2‖ₑ ∂ρ).toReal := by
      dsimp only [H]
      rw [integral_eq_lintegral_of_nonneg_ae hnonneg hsec']
      congr 1
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [Real.eNorm_eq_ofReal_abs]
    rw [hreal]
    calc (∫⁻ p : Phase × Phase, ‖K s.1 p.1 p.2 * K s.2 p.1 p.2‖ₑ ∂ρ).toReal
        ≤ (ENNReal.ofReal (g s)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
      _ = g s := ENNReal.toReal_ofReal (hg0 s)
  have hHg : (∫ s : ℝ × ℝ, H s ∂(ν.prod ν)) ≤ ∫ s : ℝ × ℝ, g s ∂(ν.prod ν) :=
    integral_mono_ae hH_int hgint hH_bound
  have hFubiniH := integral_prod_restrict_uIoc_eq_intervalIntegral hab hH_int
  have hFubiniG' := integral_prod_restrict_uIoc_eq_intervalIntegral hab hgint
  calc (∫ r in a..b, ∫ r' in a..b,
        ∫ p : Phase × Phase, |K r p.1 p.2 * K r' p.1 p.2| ∂(μ.prod μ))
      = ∫ s : ℝ × ℝ, H s ∂(ν.prod ν) := hFubiniH.symm
    _ ≤ ∫ s : ℝ × ℝ, g s ∂(ν.prod ν) := hHg
    _ = ∫ r in a..b, ∫ r' in a..b, g (r, r') := hFubiniG'

end RieszChaos.ProofsB
