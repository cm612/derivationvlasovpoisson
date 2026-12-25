module

public import RieszChaos.Proofs.HSell
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.ProofsB.SoftBetaContinuity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Soft.Setup
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-!
# Exact-Coulomb projection bound: Hilbert–Schmidt reduction

This module proves the operator/kernel reduction behind the frozen node
`exactCoulomb_projection_bound` of `RieszChaos/Soft/ExactCoulomb.lean`.

The frozen projection kernel is
`P^d_{s,t} (T^a_s - T^d_s) + (T^a_s - T^d_s)^* P^d_{s,t}` with `a = N^{-2/3}`,
`d = N^{-σ}`.  If

* the operator `P^d_{s,t}` is Hilbert–Schmidt with norm `O(√ℓ_N)`, and
* the difference kernel `T^a_s - T^d_s` represents a bounded operator of
  norm `O(d_N)` (Schur test from its `L¹` row/column bounds),

then the composed projection kernel is Hilbert–Schmidt with norm
`O(d_N √ℓ_N)`.  We prove this reduction unconditionally as a general
statement about two kernels on a probability space, and then instantiate it
to the frozen exact-Coulomb kernels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal Pointwise

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

/-! ## Hilbert–Schmidt norm tools -/

/-- The Hilbert–Schmidt norm `hsNorm` equals the norm of the basis vector
`hlJ e T` in any Hilbert basis `e`. -/
theorem hl_norm_eq_hsNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (e : HilbertBasis ι ℝ E) {T : E →L[ℝ] E}
    (hT : IsHilbertSchmidt T) : ‖hlJ e T‖ = hsNorm T hT := by
  have h1 : ‖hlJ e T‖ ^ 2 = hsNormSqAlong e T := hl_norm_sq hT e
  have h2 : hsNormSqAlong e T = hsNormSqAlong (hsBasis T hT) T :=
    hsNormSqAlong_eq_of_basis e (hsBasis T hT) T
      (hl_summable hT e) (hsBasis_summable T hT)
  have h3 : hsNormSqAlong (hsBasis T hT) T = hsNormSq T hT := rfl
  have h4 : hsNorm T hT = Real.sqrt (hsNormSq T hT) := rfl
  have hsq : ‖hlJ e T‖ ^ 2 = (hsNorm T hT) ^ 2 := by
    rw [h4, Real.sq_sqrt (hsNormSq_nonneg T hT), ← h3, ← h2, ← h1]
  calc ‖hlJ e T‖ = Real.sqrt (‖hlJ e T‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((hsNorm T hT) ^ 2) := by rw [hsq]
    _ = hsNorm T hT := Real.sqrt_sq (hsNorm_nonneg T hT)

/-- Right multiplication by a bounded operator does not increase the
Hilbert–Schmidt norm: `‖X C‖_HS ≤ ‖X‖_HS ‖C‖`. -/
theorem m14_hsNorm_comp_right_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X C : E →L[ℝ] E} (hX : IsHilbertSchmidt X) :
    ∃ h : IsHilbertSchmidt (X ∘L C), hsNorm (X ∘L C) h ≤ hsNorm X hX * ‖C‖ := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  refine ⟨hl_isHilbertSchmidt_comp_right hX C, ?_⟩
  rw [← hl_norm_eq_hsNorm e (hl_isHilbertSchmidt_comp_right hX C),
    ← hl_norm_eq_hsNorm e hX]
  exact hl_norm_comp_right hX C e

/-- Left multiplication by a bounded operator does not increase the
Hilbert–Schmidt norm: `‖C X‖_HS ≤ ‖C‖ ‖X‖_HS`. -/
theorem m14_hsNorm_comp_left_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) (C : E →L[ℝ] E) :
    ∃ h : IsHilbertSchmidt (C ∘L X), hsNorm (C ∘L X) h ≤ ‖C‖ * hsNorm X hX := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  refine ⟨hl_isHilbertSchmidt_comp_left C hX, ?_⟩
  rw [← hl_norm_eq_hsNorm e (hl_isHilbertSchmidt_comp_left C hX),
    ← hl_norm_eq_hsNorm e hX]
  exact hl_norm_comp_left C hX e

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
theorem m14_hsNorm_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X Y : E →L[ℝ] E} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) :
    ∃ h : IsHilbertSchmidt (X + Y), hsNorm (X + Y) h ≤ hsNorm X hX + hsNorm Y hY := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  refine ⟨hl_isHilbertSchmidt_add hX hY, ?_⟩
  rw [← hl_norm_eq_hsNorm e (hl_isHilbertSchmidt_add hX hY),
    ← hl_norm_eq_hsNorm e hX, ← hl_norm_eq_hsNorm e hY]
  rw [hl_add hX hY e]
  exact norm_add_le _ _

/-! ## Composition of integral kernels -/

section Composition

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Measurability of the transposed kernel. -/
theorem measurable_uncurry_transposed {Q : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry (transposedKernel Q)) := by
  have h : Function.uncurry (transposedKernel Q) = (Function.uncurry Q) ∘ Prod.swap := by
    funext p; rfl
  rw [h]
  exact hQm.comp measurable_swap

/-- A bounded measurable product of sections is integrable against a
probability measure. -/
lemma integrable_mul_section {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (_hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ) (z z' : Phase) :
    Integrable (fun w => P z w * Q w z') μ := by
  have hmeas : AEStronglyMeasurable (fun w => P z w * Q w z') μ := by
    have h1 : Measurable (fun w : Phase => P z w) :=
      hPm.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable (fun w : Phase => Q w z') :=
      hQm.comp (measurable_id.prodMk measurable_const)
    exact (h1.mul h2).aestronglyMeasurable
  refine Integrable.of_bound hmeas (CP * CQ) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hPb z w) (hQb w z') (abs_nonneg _) hCP

/-- The composition of two bounded measurable kernels represents the
composition of the corresponding integral operators. -/
theorem representsIntegralOperator_kernelComposition
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (_hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    {TP TQ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hTP : RepresentsIntegralOperator P TP)
    (hTQ : RepresentsIntegralOperator Q TQ) :
    RepresentsIntegralOperator (kernelComposition μ P Q) (TP ∘L TQ) := by
  intro f
  filter_upwards [hTP (TQ f)] with z hz
  simp only [ContinuousLinearMap.comp_apply] at hz ⊢
  rw [hz]
  -- Replace `f` by a strongly measurable representative for measurability.
  set F : Phase → ℝ := (Lp.aestronglyMeasurable f).mk (f : Phase → ℝ) with hFdef
  have hFsm : StronglyMeasurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hFae : (f : Phase → ℝ) =ᵐ[μ] F := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hFi : Integrable F μ :=
    ((Lp.memLp f).integrable one_le_two).congr hFae
  -- Step 1: expand `TQ f` inside the outer integral.
  have hstep1 : ∫ y, P z y * ((TQ f : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ =
      ∫ y, ∫ y', P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hTQ f] with y hy
    rw [hy, ← integral_const_mul]
  -- Integrability of the double integrand on the product measure.
  have hInt : Integrable (Function.uncurry fun y y' : Phase =>
      P z y * (Q y y' * (f : Phase → ℝ) y')) (μ.prod μ) := by
    have haesm : AEStronglyMeasurable (fun p : Phase × Phase =>
        P z p.1 * (Q p.1 p.2 * F p.2)) (μ.prod μ) := by
      have h1 : StronglyMeasurable (fun p : Phase × Phase => P z p.1) :=
        (hPm.comp (measurable_const.prodMk measurable_fst)).stronglyMeasurable
      have h2 : StronglyMeasurable (fun p : Phase × Phase => Q p.1 p.2) :=
        hQm.stronglyMeasurable
      have h3 : StronglyMeasurable (fun p : Phase × Phase => F p.2) :=
        hFsm.comp_measurable measurable_snd
      exact (h1.mul (h2.mul h3)).aestronglyMeasurable
    have hae : (fun p : Phase × Phase => P z p.1 * (Q p.1 p.2 * (f : Phase → ℝ) p.2))
        =ᵐ[μ.prod μ] (fun p : Phase × Phase => P z p.1 * (Q p.1 p.2 * F p.2)) := by
      have hμ0 : μ {x : Phase | ¬ ((f : Phase → ℝ) x = F x)} = 0 := (ae_iff).1 hFae
      have h2 : ∀ᵐ p : Phase × Phase ∂(μ.prod μ), (f : Phase → ℝ) p.2 = F p.2 := by
        rw [ae_iff]
        have e : {p : Phase × Phase | ¬ ((f : Phase → ℝ) p.2 = F p.2)} =
            (Set.univ : Set Phase) ×ˢ {x : Phase | ¬ ((f : Phase → ℝ) x = F x)} := by
          ext p; simp
        rw [e, Measure.prod_prod]
        simp [hμ0]
      filter_upwards [h2] with p hp
      rw [hp]
    have hdom : Integrable (fun p : Phase × Phase =>
        CP * CQ * |F p.2|) (μ.prod μ) := by
      have hfabs : Integrable (fun y : Phase => |F y|) μ := hFi.norm
      exact (hfabs.comp_snd μ).const_mul (CP * CQ)
    have hbound : ∀ᵐ p : Phase × Phase ∂(μ.prod μ),
        ‖P z p.1 * (Q p.1 p.2 * F p.2)‖ ≤ CP * CQ * |F p.2| := by
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |P z p.1| * (|Q p.1 p.2| * |F p.2|)
          ≤ CP * (CQ * |F p.2|) :=
            mul_le_mul (hPb z p.1)
              (mul_le_mul_of_nonneg_right (hQb p.1 p.2) (abs_nonneg _))
              (by positivity) hCP
        _ = CP * CQ * |F p.2| := by ring
    have hIntF : Integrable (fun p : Phase × Phase =>
        P z p.1 * (Q p.1 p.2 * F p.2)) (μ.prod μ) :=
      hdom.mono' haesm hbound
    exact hIntF.congr hae.symm
  -- Step 2: swap the two integrals.
  have hswap := integral_integral_swap hInt
  -- Step 3: pull out the constant factor `f y'`.
  have hstep3 : ∫ y', ∫ y, P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ =
      ∫ y', kernelComposition μ P Q z y' * (f : Phase → ℝ) y' ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    dsimp only
    have h1 : ∫ y, P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ =
        (∫ y, P z y * Q y y' ∂μ) * (f : Phase → ℝ) y' := by
      rw [show (fun y => P z y * (Q y y' * (f : Phase → ℝ) y')) =
          (fun y => (P z y * Q y y') * (f : Phase → ℝ) y') by funext y; ring]
      exact integral_mul_const _ _
    rw [h1]
    rfl
  calc ∫ y, P z y * ((TQ f : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ
      = ∫ y, ∫ y', P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ := hstep1
    _ = ∫ y', ∫ y, P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ := hswap
    _ = ∫ y', kernelComposition μ P Q z y' * (f : Phase → ℝ) y' ∂μ := hstep3

end Composition

/-! ## Kernel sum representation and norm bounds -/

section KernelBounds

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- A sum of two kernels represents the sum of the operators when both
sections are integrable. -/
lemma representsIntegralOperator_add
    {K1 K2 : Phase → Phase → ℝ}
    {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h1 : RepresentsIntegralOperator K1 T1) (h2 : RepresentsIntegralOperator K2 T2)
    (hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K1 x y * (g : Phase → ℝ) y) μ)
    (hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K2 x y * (g : Phase → ℝ) y) μ) :
    RepresentsIntegralOperator (fun z z' => K1 z z' + K2 z z') (T1 + T2) := by
  intro g
  filter_upwards [h1 g, h2 g, hi1 g, hi2 g, Lp.coeFn_add (T1 g) (T2 g)] with x e1 e2 i1 i2 es
  have hsumg : (T1 + T2) g = T1 g + T2 g := rfl
  rw [hsumg, es, Pi.add_apply, e1, e2, ← integral_add i1 i2]
  congr 1
  funext y
  simp only [add_mul]

/-- Measurability in `(z,z')` of the kernel composition `∫ w, P z w Q w z'`. -/
lemma measurable_kernelComposition {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry (kernelComposition μ P Q)) := by
  have hF : StronglyMeasurable (fun q : (Phase × Phase) × Phase =>
      P q.1.1 q.2 * Q q.2 q.1.2) := by
    have h1 : StronglyMeasurable (fun q : (Phase × Phase) × Phase => P q.1.1 q.2) :=
      (hPm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    have h2 : StronglyMeasurable (fun q : (Phase × Phase) × Phase => Q q.2 q.1.2) :=
      (hQm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
    exact h1.mul h2
  have hcomp : StronglyMeasurable (fun p : Phase × Phase =>
      ∫ w : Phase, P p.1 w * Q w p.2 ∂μ) :=
    StronglyMeasurable.integral_prod_right' (ν := μ) hF
  have hfun : Function.uncurry (kernelComposition μ P Q) =
      fun p : Phase × Phase => ∫ w : Phase, P p.1 w * Q w p.2 ∂μ := by
    funext p; rfl
  rw [hfun]
  exact hcomp.measurable

/-- Absolute bound of a kernel composition by the product of sup bounds. -/
lemma abs_kernelComposition_le {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (_hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ) (z z' : Phase) :
    |kernelComposition μ P Q z z'| ≤ CP * CQ := by
  have hint : Integrable (fun w => P z w * Q w z') μ :=
    integrable_mul_section hPm hQm hCP _hCQ hPb hQb z z'
  have hconst : Integrable (fun _ : Phase => CP * CQ) μ := integrable_const _
  have hmono : |kernelComposition μ P Q z z'| ≤ ∫ w, |P z w * Q w z'| ∂μ := by
    unfold kernelComposition
    exact abs_integral_le_integral_abs
  have hle : ∫ w, |P z w * Q w z'| ∂μ ≤ CP * CQ := by
    calc ∫ w, |P z w * Q w z'| ∂μ
        ≤ ∫ _w : Phase, CP * CQ ∂μ := by
          refine integral_mono hint.norm hconst fun w => ?_
          rw [abs_mul]
          exact mul_le_mul (hPb z w) (hQb w z') (abs_nonneg _) hCP
      _ = CP * CQ := by
          rw [integral_const, probReal_univ, one_smul]
  exact hmono.trans hle

/-- The Hilbert–Schmidt norm is independent of the Hilbert–Schmidt witness. -/
theorem m14_hsNorm_congr_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (h1 h2 : IsHilbertSchmidt A) :
    hsNorm A h1 = hsNorm A h2 := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  rw [← hl_norm_eq_hsNorm e h1, hl_norm_eq_hsNorm e h2]

/-- **Abstract projection bound.** Let `P` and `Q` be bounded measurable
kernels representing operators `TP`, `TQ` on `L²(μ)`, with `TP`
Hilbert–Schmidt. Then the two-particle projection kernel
`P Q + Q^* P` is Hilbert–Schmidt with squared kernel norm at most
`(2 ‖TP‖_HS ‖TQ‖)²`. -/
theorem kernelHSSq_projection_le {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    {TP TQ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hTP : RepresentsIntegralOperator P TP)
    (hTQ : RepresentsIntegralOperator Q TQ)
    (hHS : IsHilbertSchmidt TP) :
    kernelHSSq μ (fun z z' => kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z') ≤
      (2 * hsNorm TP hHS * ‖TQ‖) ^ 2 := by
  set R : Phase → Phase → ℝ := fun z z' =>
    kernelComposition μ P Q z z' + kernelComposition μ (transposedKernel Q) P z z' with hR
  -- representation of each piece
  have hcomp1 : RepresentsIntegralOperator (kernelComposition μ P Q) (TP ∘L TQ) :=
    representsIntegralOperator_kernelComposition hPm hQm hCP hCQ hPb hQb hTP hTQ
  have hQK : IsHilbertSchmidtKernel μ Q :=
    hk_isHilbertSchmidtKernel hQm (fun z z' => by rw [Real.norm_eq_abs]; exact hQb z z')
  have hTQadj : RepresentsIntegralOperator (transposedKernel Q) (TQ†) :=
    representsIntegralOperator_adjoint_of_hilbertSchmidt_proof hQK hTQ
  have hcomp2 : RepresentsIntegralOperator (kernelComposition μ (transposedKernel Q) P)
      (ContinuousLinearMap.adjoint TQ ∘L TP) :=
    representsIntegralOperator_kernelComposition (measurable_uncurry_transposed hQm) hPm
      hCQ hCP (fun z z' => hQb z' z) hPb hTQadj hTP
  -- row integrability for the sum
  have hR1b : ∀ z z', ‖kernelComposition μ P Q z z'‖ ≤ CP * CQ := fun z z' => by
    rw [Real.norm_eq_abs]
    exact abs_kernelComposition_le (μ := μ) hPm hQm hCP hCQ hPb hQb z z'
  have hR2b : ∀ z z', ‖kernelComposition μ (transposedKernel Q) P z z'‖ ≤ CP * CQ := fun z z' => by
    rw [Real.norm_eq_abs]
    have h := abs_kernelComposition_le (μ := μ) (measurable_uncurry_transposed hQm) hPm
      hCQ hCP (fun z z' => hQb z' z) hPb z z'
    simpa [mul_comm] using h
  have hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      Integrable (fun y => kernelComposition μ P Q x y * (g : Phase → ℝ) y) μ :=
    fun g => Eventually.of_forall fun x =>
      hk_integrable_mul (μ := μ) (measurable_kernelComposition hPm hQm) hR1b x g
  have hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      Integrable (fun y => kernelComposition μ (transposedKernel Q) P x y *
        (g : Phase → ℝ) y) μ :=
    fun g => Eventually.of_forall fun x =>
      hk_integrable_mul (μ := μ)
        (measurable_kernelComposition (measurable_uncurry_transposed hQm) hPm) hR2b x g
  have hRrep : RepresentsIntegralOperator R ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP)) :=
    representsIntegralOperator_add hcomp1 hcomp2 hi1 hi2
  -- boundedness and measurability of `R`
  have hRb : ∀ z z', ‖R z z'‖ ≤ 2 * (CP * CQ) := by
    intro z z'
    rw [Real.norm_eq_abs]
    calc |kernelComposition μ P Q z z' +
          kernelComposition μ (transposedKernel Q) P z z'|
        ≤ |kernelComposition μ P Q z z'| +
          |kernelComposition μ (transposedKernel Q) P z z'| := abs_add_le _ _
      _ ≤ CP * CQ + CP * CQ := add_le_add (hR1b z z') (by simpa [Real.norm_eq_abs] using hR2b z z')
      _ = 2 * (CP * CQ) := by ring
  have hRmeas : Measurable (Function.uncurry R) := by
    have h1 := measurable_kernelComposition (μ := μ) hPm hQm
    have h2 := measurable_kernelComposition (μ := μ) (measurable_uncurry_transposed hQm) hPm
    have hsum : Function.uncurry R = fun p : Phase × Phase =>
        Function.uncurry (kernelComposition μ P Q) p +
          Function.uncurry (kernelComposition μ (transposedKernel Q) P) p := by
      funext p; rfl
    rw [hsum]
    exact h1.add h2
  -- Hilbert–Schmidt norm bound
  obtain ⟨ι, e, hcount⟩ := hk_exists_countable_basis μ
  have : Countable ι := hcount
  have hHS1 : IsHilbertSchmidt (TP ∘L TQ) := hl_isHilbertSchmidt_comp_right hHS TQ
  have hHS2 : IsHilbertSchmidt (ContinuousLinearMap.adjoint TQ ∘L TP) :=
    hl_isHilbertSchmidt_comp_left (ContinuousLinearMap.adjoint TQ) hHS
  have hN1 : ‖hlJ e (TP ∘L TQ)‖ ≤ hsNorm TP hHS * ‖TQ‖ := by
    have h := hl_norm_comp_right hHS TQ e
    rwa [hl_norm_eq_hsNorm e hHS] at h
  have hN2 : ‖hlJ e (ContinuousLinearMap.adjoint TQ ∘L TP)‖ ≤ ‖TQ‖ * hsNorm TP hHS := by
    have h := hl_norm_comp_left (ContinuousLinearMap.adjoint TQ) hHS e
    have hn : ‖ContinuousLinearMap.adjoint TQ‖ = ‖TQ‖ := by simp
    have h2 : ‖hlJ e TP‖ = hsNorm TP hHS := hl_norm_eq_hsNorm e hHS
    rwa [hn, h2] at h
  have hNsum : ‖hlJ e ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP))‖ ≤
      2 * hsNorm TP hHS * ‖TQ‖ := by
    rw [hl_add hHS1 hHS2 e]
    calc ‖hlJ e (TP ∘L TQ) + hlJ e (ContinuousLinearMap.adjoint TQ ∘L TP)‖
        ≤ ‖hlJ e (TP ∘L TQ)‖ + ‖hlJ e (ContinuousLinearMap.adjoint TQ ∘L TP)‖ :=
          norm_add_le _ _
      _ ≤ hsNorm TP hHS * ‖TQ‖ + ‖TQ‖ * hsNorm TP hHS := add_le_add hN1 hN2
      _ = 2 * hsNorm TP hHS * ‖TQ‖ := by ring
  have hEq : kernelHSSq μ R =
      ‖hlJ e ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP))‖ ^ 2 := by
    unfold kernelHSSq
    exact (hk_norm_sq e hRmeas hRb hRrep).symm
  rw [hEq]
  calc ‖hlJ e ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP))‖ ^ 2
      ≤ (2 * hsNorm TP hHS * ‖TQ‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hNsum 2

end KernelBounds

/-! ## Exact-Coulomb instantiation of the projection reduction -/

section SoftInstance

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- The squared kernel norm is nonnegative. -/
lemma kernelHSSq_nonneg' (R : Phase → Phase → ℝ) : 0 ≤ kernelHSSq μ R := by
  unfold kernelHSSq
  exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _

/-- Schur test in the form needed for the cutoff kernel: uniform `L¹` row and
column bounds give a representing operator with norm at most the geometric
mean `√(a b)`. -/
theorem exists_represents_of_lintegral_bounds {Q : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖Q x y‖ₑ ∂μ ≤ ENNReal.ofReal a)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖Q x y‖ₑ ∂μ ≤ ENNReal.ofReal b) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      RepresentsIntegralOperator Q T ∧ ‖T‖ ≤ Real.sqrt (a * b) := by
  have hrow' : ∀ᵐ x ∂μ, ∫⁻ y, ‖Q x y‖ₑ ∂μ ≤ (↑(NNReal.mk a ha) : ENNReal) := by
    filter_upwards [hrow] with x hx
    rwa [ENNReal.ofReal_eq_coe_nnreal ha] at hx
  have hcol' : ∀ᵐ y ∂μ, ∫⁻ x, ‖Q x y‖ₑ ∂μ ≤ (↑(NNReal.mk b hb) : ENNReal) := by
    filter_upwards [hcol] with y hy
    rwa [ENNReal.ofReal_eq_coe_nnreal hb] at hy
  obtain ⟨T, hT⟩ := pr_schur_exists_operator (Cr := NNReal.mk a ha) (Cc := NNReal.mk b hb)
    hQm hrow' hcol'
  refine ⟨T, fun f => hT f, ?_⟩
  exact pr_norm_of_rep hQm (fun f => hT f) ha hb hrow hcol

end SoftInstance

/-! ## Exact-Coulomb instantiation of the projection reduction -/

section SoftInstanceCoulomb

/-- The truncation scale `a_N = N^{-2/3}` of TeX 3375 (same total convention
as `exactTruncationScale`). -/
noncomputable def softTruncationScale (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(2 / 3 : ℝ))

/-- The difference kernel `T_s^a - T_s^d` in the fixed initial Vlasov frame,
with `a = N^{-2/3}` and `d = N^{-σ}`.  This is the kernel `Q` occurring in
`exactCoulombProjectionKernel`. -/
noncomputable def projectionDifferenceKernel (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (σ : ℝ) (N : ℕ) (s : ℝ) :
    Phase → Phase → ℝ :=
  fun z z' =>
    regularisedPulledBackKernel 2 χ (softTruncationScale N) f Φ s z z' -
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ s z z'

/-- The Hilbert–Schmidt bound on `P^d_{s,t} = I - (U^d_{t,s})^* U^d_{t,s}`,
stated as an explicit analytic input (`O(√ℓ_N)` uniformly in `s,t`). -/
def ExactCoulombProjectionHSBound {σ : ℝ} {f : ℝ → Phase → ℝ}
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (T : ℝ) : Prop :=
  ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ h : IsHilbertSchmidt (P_R (Ud N) s t),
        hsNorm (P_R (Ud N) s t) h ≤ Cp * Real.sqrt (softLogScale σ N)

/-- The Schur/operator-norm bound on the difference kernel `T^a - T^d`,
stated as an explicit analytic input (`O(d_N)` uniformly in `s`). -/
def ExactCoulombProjectionCutoffBound {σ : ℝ} {f : ℝ → Phase → ℝ}
    (Q : ℕ → ℝ → Phase → Phase → ℝ) (T : ℝ) : Prop :=
  ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∃ TQ : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
        RepresentsIntegralOperator (Q N s) TQ ∧
          ‖TQ‖ ≤ Cq * softCutoffScale σ N

/-! ### Pointwise and measurability bounds for the difference kernel -/

lemma softTruncationScale_pos {N : ℕ} (hN : 0 < N) : 0 < softTruncationScale N := by
  unfold softTruncationScale
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

lemma m14_density_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hf.regularity.slice_contDiff t ht).continuous.measurable).ennreal_ofReal

lemma m14_spatialDensity_nonneg {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (y : Pos) :
    0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => (SoftProfileCoulomb.positive_at hf ht (y, v)).le

lemma m14_spatialDensity_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hf.classical.integrable t ht
  have hF := ((integrable_prod_iff hint.aestronglyMeasurable).1 hint).2
  refine hF.congr (Filter.Eventually.of_forall fun y => ?_)
  show ∫ v : Pos, ‖f t (y, v)‖ = spatialDensity f t y
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    Real.norm_of_nonneg (SoftProfileCoulomb.positive_at hf ht (y, v)).le)

lemma m14_isProbabilityMeasure_vlasovMeasure_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hT0 : 0 < T0) (hf : SoftProfileCoulomb T0 f) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := hf.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := Eventually.of_forall fun z => le_of_lt (hf.positive z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hf.initial_mass_one]
  simp

lemma m14_spatialDensity_integral {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∫ y : Pos, spatialDensity f t y = 1 := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  have hprob : IsProbabilityMeasure (vlasovMeasure f t) := by
    rw [← (hΦ.pushes_measure t ht).map_eq]; infer_instance
  have hI := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t :=
    Eventually.of_forall fun z => (SoftProfileCoulomb.positive_at hf ht z).le
  have h1 : (vlasovMeasure f t) Set.univ = ENNReal.ofReal (∫ z : Phase, f t z) := by
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
  have h2 : (vlasovMeasure f t) Set.univ = 1 := hprob.measure_univ
  rw [h2] at h1
  have hmass : ∫ z : Phase, f t z = 1 := ENNReal.ofReal_eq_one.mp h1.symm
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hI
  calc ∫ y : Pos, spatialDensity f t y
      = ∫ y : Pos, ∫ v : Pos, f t (y, v) := rfl
    _ = ∫ z : Phase, f t z := by
        rw [Measure.volume_eq_prod]
        exact (integral_prod _ hint).symm
    _ = 1 := hmass

lemma m14_kernel_field_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {G : Pos → Pos} (hGm : Measurable G) :
    Measurable (fun x : Pos => ∫ y : Pos, spatialDensity f t y • G (x - y)) := by
  have hρ : StronglyMeasurable (fun y : Pos => spatialDensity f t y) :=
    (soft_spatialDensity_continuous hf ht).stronglyMeasurable
  have hF : StronglyMeasurable (fun p : Pos × Pos =>
      spatialDensity f t p.2 • G (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul
      (hGm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (hF.integral_prod_right').measurable

lemma m14_regField_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Measurable (fun x : Pos => regularisedRieszField 2 χ R f t x) := by
  unfold regularisedRieszField
  exact m14_kernel_field_measurable hf ht (pr_regKernel_measurable (α := 2) hχ hR)

lemma m14_regField_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    ‖regularisedRieszField 2 χ R f t x‖ ≤ R ^ (-2 : ℝ) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  unfold regularisedRieszField
  have hρI := m14_spatialDensity_integrable hf ht
  calc ‖∫ y : Pos, spatialDensity f t y • regularisedKernel 2 χ R (x - y)‖
      ≤ ∫ y : Pos, R ^ (-2 : ℝ) * spatialDensity f t y := by
        refine norm_integral_le_of_norm_le (hρI.const_mul _) (Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (m14_spatialDensity_nonneg hf ht y)]
        have hb := mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hR (x - y))
          (m14_spatialDensity_nonneg hf ht y)
        simpa [mul_comm] using hb
    _ = R ^ (-2 : ℝ) := by
        rw [integral_const_mul, m14_spatialDensity_integral hf hΦ hT0 ht, mul_one]

lemma m14_score_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => velocityScore f t z) := by
  have hc := soft_velocityScore_continuousOn hf hT0
  have hcomp : ContinuousOn ((fun p : ℝ × Phase => velocityScore f p.1 p.2) ∘
      (fun z : Phase => (t, z))) (univ : Set Phase) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.mp (by simpa [Function.comp_def] using hcomp)

lemma m14_reg_pulled_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t)) := by
  have hKm := pr_regKernel_measurable (α := 2) hχ hR
  have hΦm : Measurable (Φ t 0) := (hΦ.pushes_measure t ht).measurable
  have hψ := (m14_score_continuous hf hT0 ht).measurable
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have h1 : Measurable (fun p : Phase × Phase => regularisedKernel 2 χ R (p.1.1 - p.2.1)) :=
    hKm.comp (hp1.sub hp2)
  have h2 : Measurable (fun p : Phase × Phase => regularisedRieszField 2 χ R f t p.1.1) :=
    (m14_regField_measurable hf ht hχ hR).comp hp1
  have hF : Measurable (fun p : Phase × Phase => regularisedForceKernel 2 χ R f t p.1 p.2) :=
    h1.sub h2
  have hcomp : Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ R f t (Φ t 0 p.1) (Φ t 0 p.2)) := by
    have hG := hF.comp ((hΦm.comp measurable_fst).prodMk (hΦm.comp measurable_snd))
    exact Measurable.inner (hψ.comp (hΦm.comp measurable_fst)) hG
  exact hcomp

lemma m14_regPulled_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ R f Φ t z z'| ≤
        B * (R ^ (-2 : ℝ) + R ^ (-2 : ℝ)) := by
  obtain ⟨B, hB0, hB⟩ := hf.score_boundedLipschitz.bounded
  refine ⟨B, hB0, fun t ht z z' => ?_⟩
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hK := pr_regKernel_bound hα hχ hR (position (Φ t 0 z) - position (Φ t 0 z'))
  have hE := m14_regField_bound hf hΦ hT0 hχ hR ht (position (Φ t 0 z))
  refine mul_le_mul (hB t ht _) ((norm_sub_le _ _).trans (add_le_add hK hE))
    (norm_nonneg _) hB0

lemma m14_projectionDifferenceKernel_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {σ : ℝ} (hσ0 : 0 < σ)
    {N : ℕ} (hN : 1 < N) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (projectionDifferenceKernel χ f Φ σ N s)) := by
  have ha0 : 0 < softTruncationScale N := softTruncationScale_pos (by omega)
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have h1 := m14_reg_pulled_measurable hf hΦ hT0 hχ ha0 hs
  have h2 := m14_reg_pulled_measurable hf hΦ hT0 hχ hd0 hs
  have hfun : Function.uncurry (projectionDifferenceKernel χ f Φ σ N s) =
      fun p : Phase × Phase =>
        Function.uncurry (regularisedPulledBackKernel 2 χ (softTruncationScale N) f Φ s) p -
        Function.uncurry (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ s) p := by
    funext p; rfl
  rw [hfun]
  exact h1.sub h2

lemma m14_projectionDifferenceKernel_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {σ : ℝ} (hσ0 : 0 < σ)
    {N : ℕ} (hN : 1 < N) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ s ∈ softTimeInterval T0, ∀ z z' : Phase,
      |projectionDifferenceKernel χ f Φ σ N s z z'| ≤ CQ := by
  obtain ⟨B, hB0, hB⟩ := m14_regPulled_bound hf hΦ hT0 hχ
    (softTruncationScale_pos (by omega : 0 < N))
  obtain ⟨B', hB0', hB'⟩ := m14_regPulled_bound hf hΦ hT0 hχ
    (softCutoffScale_pos (by omega : 0 < N))
  refine ⟨B * (softTruncationScale N ^ (-2 : ℝ) + softTruncationScale N ^ (-2 : ℝ)) +
      B' * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)),
    add_nonneg (mul_nonneg hB0 (add_nonneg (Real.rpow_nonneg (softTruncationScale_pos (by omega : 0 < N)).le _) (Real.rpow_nonneg (softTruncationScale_pos (by omega : 0 < N)).le _)))
      (mul_nonneg hB0' (add_nonneg (Real.rpow_nonneg (softCutoffScale_pos (by omega : 0 < N)).le _) (Real.rpow_nonneg (softCutoffScale_pos (by omega : 0 < N)).le _))),
    fun s hs z z' => ?_⟩
  unfold projectionDifferenceKernel
  exact (abs_sub _ _).trans (add_le_add (hB s hs z z') (hB' s hs z z'))

/-! ### The projection bound from the two analytic inputs -/

/-- **Projection bound from the two analytic inputs.**  If `Pkernel`
represents `P^d_{s,t} = P_R (Ud N) s t` with Hilbert–Schmidt norm
`O(√ℓ_N)`, and the difference kernel `T^a - T^d` represents a bounded
operator of norm `O(d_N)`, then the frozen two-particle projection kernel
has Hilbert–Schmidt norm `O(d_N √ℓ_N)`. -/
theorem exactCoulomb_projection_bound_of_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P N s t) (P_R (Ud N) s t))
    (hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => P N s t p.1 p.2))
    (hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |P N s t z z'| ≤ CP / softCutoffScale σ N)
    (hPHS : ExactCoulombProjectionHSBound (σ := σ) (f := f) P Ud T)
    (hQcut : ExactCoulombProjectionCutoffBound (σ := σ) (f := f)
      (projectionDifferenceKernel χ f Φ σ) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
          (fun z z' =>
            kernelComposition (vlasovMeasure f 0) (P N s t)
                (projectionDifferenceKernel χ f Φ σ N s) z z' +
              kernelComposition (vlasovMeasure f 0)
                (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
                (P N s t) z z'))
          ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  obtain ⟨CP, hCP0, hPbdd'⟩ := hPbdd
  obtain ⟨Cp, hCp0, hPHS'⟩ := hPHS
  obtain ⟨Cq, hCq0, hQC⟩ := hQcut
  refine ⟨2 * Cp * Cq, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hCp0) hCq0
  filter_upwards [hPHS', hQC, hPcont, hPbdd',
    Filter.eventually_ge_atTop 2] with N hPHS_N hQC_N hPcont_N hPb_N hN2
  intro s hs t ht
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hCPd_nonneg : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hdpos.le
  obtain ⟨CQ, hCQ0, hQbdef⟩ :=
    m14_projectionDifferenceKernel_bound hf hΦ hT0 hχ hσ0 (by omega : 1 < N)
  have hQb : ∀ z z', |projectionDifferenceKernel χ f Φ σ N s z z'| ≤ CQ :=
    hQbdef s hsT0
  have hPbound : ∀ z z', |P N s t z z'| ≤ CP / softCutoffScale σ N := hPb_N s hsT0 t htT0
  have hPmeast : Measurable (Function.uncurry (P N s t)) :=
    (hPcont_N s hsT0 t htT0).continuous.measurable
  have hQmeast : Measurable (Function.uncurry (projectionDifferenceKernel χ f Φ σ N s)) :=
    m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hsT0
  obtain ⟨hHSP, hHSPnorm⟩ := hPHS_N s hs t ht
  obtain ⟨TQ, hTQrep, hTQnorm⟩ := hQC_N s hs
  have hle := kernelHSSq_projection_le (μ := vlasovMeasure f 0)
    (P := P N s t) (Q := projectionDifferenceKernel χ f Φ σ N s)
    hPmeast hQmeast hCPd_nonneg hCQ0 hPbound hQb (hPrep N s hsT0 t htT0) hTQrep hHSP
  have hmul : hsNorm (P_R (Ud N) s t) hHSP * ‖TQ‖ ≤
      (Cp * Real.sqrt (softLogScale σ N)) * (Cq * softCutoffScale σ N) :=
    mul_le_mul hHSPnorm hTQnorm (norm_nonneg TQ)
      (mul_nonneg hCp0 (Real.sqrt_nonneg _))
  have hXnonneg : 0 ≤ 2 * Cp * Cq * softCutoffScale σ N * Real.sqrt (softLogScale σ N) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp0) hCq0)
      (softCutoffScale_nonneg σ N)) (Real.sqrt_nonneg _)
  have hle2 : kernelHSSq (vlasovMeasure f 0)
      (fun z z' =>
        kernelComposition (vlasovMeasure f 0) (P N s t)
            (projectionDifferenceKernel χ f Φ σ N s) z z' +
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
            (P N s t) z z') ≤
      (2 * Cp * Cq * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 2 := by
    calc kernelHSSq (vlasovMeasure f 0) _
        ≤ (2 * hsNorm (P_R (Ud N) s t) hHSP * ‖TQ‖) ^ 2 := hle
      _ ≤ (2 * Cp * Cq * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 2 := by
          apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num)
            (hsNorm_nonneg _ _)) (norm_nonneg _))
          calc 2 * hsNorm (P_R (Ud N) s t) hHSP * ‖TQ‖
              = 2 * (hsNorm (P_R (Ud N) s t) hHSP * ‖TQ‖) := by ring
            _ ≤ 2 * ((Cp * Real.sqrt (softLogScale σ N)) *
                  (Cq * softCutoffScale σ N)) :=
                mul_le_mul_of_nonneg_left hmul (by norm_num)
            _ = 2 * Cp * Cq * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by ring
  have hsqrt := Real.sqrt_le_sqrt hle2
  rwa [Real.sqrt_sq hXnonneg] at hsqrt

/-- **Projection bound from `L¹` row/column bounds.**  Instead of assuming the
difference kernel already represents a bounded operator, it is enough to give
its two Schur `L¹` bounds (both `O(d_N)`). -/
theorem exactCoulomb_projection_bound_of_lintegral_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P N s t) (P_R (Ud N) s t))
    (hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => P N s t p.1 p.2))
    (hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |P N s t z z'| ≤ CP / softCutoffScale σ N)
    (hPHS : ExactCoulombProjectionHSBound (σ := σ) (f := f) P Ud T)
    (hQrow : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ z ∂(vlasovMeasure f 0),
        ∫⁻ z', ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0)
          ≤ ENNReal.ofReal (Cq * softCutoffScale σ N))
    (hQcol : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ᵐ z' ∂(vlasovMeasure f 0),
        ∫⁻ z, ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0)
          ≤ ENNReal.ofReal (Cq * softCutoffScale σ N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
          (fun z z' =>
            kernelComposition (vlasovMeasure f 0) (P N s t)
                (projectionDifferenceKernel χ f Φ σ N s) z z' +
              kernelComposition (vlasovMeasure f 0)
                (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
                (P N s t) z z'))
          ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  obtain ⟨Cq1, hCq10, hQrow'⟩ := hQrow
  obtain ⟨Cq2, hCq20, hQcol'⟩ := hQcol
  refine exactCoulomb_projection_bound_of_inputs hTpos hT hσ0 hT0 hχ hf hΦ
    P Ud hPrep hPcont hPbdd hPHS ?_
  refine ⟨max Cq1 Cq2, le_trans hCq10 (le_max_left _ _), ?_⟩
  filter_upwards [hQrow', hQcol', Filter.eventually_ge_atTop 2]
    with N hrow hcol hN2
  intro s hs
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have ha0 : 0 < softTruncationScale N := softTruncationScale_pos (by omega)
  have hmeas : Measurable (Function.uncurry (projectionDifferenceKernel χ f Φ σ N s)) :=
    m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hsT0
  have hdnonneg : 0 ≤ (max Cq1 Cq2) * softCutoffScale σ N :=
    mul_nonneg (le_trans hCq10 (le_max_left _ _)) hdpos.le
  have hrow_le : ∀ᵐ z ∂(vlasovMeasure f 0),
      ∫⁻ z', ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal (max Cq1 Cq2 * softCutoffScale σ N) := by
    filter_upwards [hrow s (Set.mem_Icc.mpr ⟨hs.1, hs.2⟩)] with z hz
    refine hz.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hdpos.le
  have hcol_le : ∀ᵐ z' ∂(vlasovMeasure f 0),
      ∫⁻ z, ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal (max Cq1 Cq2 * softCutoffScale σ N) := by
    filter_upwards [hcol s (Set.mem_Icc.mpr ⟨hs.1, hs.2⟩)] with z' hz'
    refine hz'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hdpos.le
  obtain ⟨TQ, hTQrep, hTQnorm⟩ := exists_represents_of_lintegral_bounds
    hmeas hdnonneg hdnonneg hrow_le hcol_le
  have hTQnorm' : ‖TQ‖ ≤ (max Cq1 Cq2) * softCutoffScale σ N := by
    have hsq : Real.sqrt ((max Cq1 Cq2) * softCutoffScale σ N *
        ((max Cq1 Cq2) * softCutoffScale σ N)) = (max Cq1 Cq2) * softCutoffScale σ N :=
      Real.sqrt_mul_self hdnonneg
    rwa [hsq] at hTQnorm
  exact ⟨TQ, hTQrep, hTQnorm'⟩

end SoftInstanceCoulomb

/-! ## The Coulomb cutoff integral in `L¹` -/

section CutoffIntegral

/-- The universal Coulomb cutoff core integral `∫_{|u| ≤ 1} |u|^{-2} du` in `ℝ³`. -/
noncomputable def m14CutoffCoreIntegral : ℝ :=
  ∫ u : Pos in Metric.ball (0 : Pos) 1, ‖u‖ ^ (-2 : ℝ)

lemma m14_cutoffCoreIntegrable :
    IntegrableOn (fun u : Pos => ‖u‖ ^ (-2 : ℝ)) (Metric.ball (0 : Pos) 1) volume := by
  have hdim : (1 : ℕ) ≤ Module.finrank ℝ Pos := by norm_num [Pos]
  have hα : (2 : ℝ) < ((Module.finrank ℝ Pos : ℕ) : ℝ) := by norm_num [Pos]
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
    (r := (1 : ℝ)) (C := (1 : ℝ)) (α := (2 : ℝ)) hdim hα ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact le_of_eq (one_mul _).symm
  · exact (by measurability : Measurable (fun u : Pos => ‖u‖ ^ (-2 : ℝ))).aestronglyMeasurable

lemma m14_ball_integrable_rpow {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : Pos => ‖u‖ ^ (-2 : ℝ)) (Metric.ball (0 : Pos) R) volume := by
  have hdim : (1 : ℕ) ≤ Module.finrank ℝ Pos := by norm_num [Pos]
  have hα : (2 : ℝ) < ((Module.finrank ℝ Pos : ℕ) : ℝ) := by norm_num [Pos]
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
    (r := R) (C := (1 : ℝ)) (α := (2 : ℝ)) hdim hα ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact le_of_eq (one_mul _).symm
  · exact (by measurability : Measurable (fun u : Pos => ‖u‖ ^ (-2 : ℝ))).aestronglyMeasurable

lemma m14_cutoff_ball_integral (R : ℝ) (hR : 0 < R) :
    ∫ y : Pos in Metric.ball (0 : Pos) R, ‖y‖ ^ (-2 : ℝ) =
      R * m14CutoffCoreIntegral := by
  have hRne : R ≠ 0 := hR.ne'
  have h := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Pos))
    (F := ℝ) (f := fun y : Pos => ‖y‖ ^ (-2 : ℝ)) (s := Metric.ball (0 : Pos) 1) hR
  have hsmul : R • Metric.ball (0 : Pos) 1 = Metric.ball (0 : Pos) R := by
    rw [smul_ball hRne]
    simp [Real.norm_of_nonneg hR.le]
  rw [hsmul] at h
  have hlhs : ∫ x in Metric.ball (0 : Pos) 1, ‖R • x‖ ^ (-2 : ℝ) =
      R ^ (-2 : ℝ) * m14CutoffCoreIntegral := by
    have hfun : (fun x : Pos => ‖R • x‖ ^ (-2 : ℝ)) =
        fun x : Pos => R ^ (-2 : ℝ) * ‖x‖ ^ (-2 : ℝ) := by
      funext x
      rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg x)]
    rw [hfun, integral_const_mul]
    rfl
  rw [hlhs] at h
  have hfin : Module.finrank ℝ Pos = 3 := by simp [Pos]
  rw [hfin] at h
  have h3 : (0 : ℝ) < R ^ 3 := pow_pos hR 3
  have hR3 : (R ^ 3)⁻¹ * (∫ y : Pos in Metric.ball (0 : Pos) R, ‖y‖ ^ (-2 : ℝ)) =
      R ^ (-2 : ℝ) * m14CutoffCoreIntegral := h.symm
  have hmul := congrArg (fun t : ℝ => R ^ 3 * t) hR3
  rw [← mul_assoc, mul_inv_cancel₀ h3.ne', one_mul] at hmul
  have hcoef : R ^ 3 * R ^ (-2 : ℝ) = R := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le,
      Real.rpow_natCast]
    field_simp [hRne]
  rw [← mul_assoc, hcoef] at hmul
  exact hmul

lemma m14_cutoff_difference_kernel_eq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (y : Pos) :
    regularisedKernel 2 χ a y - regularisedKernel 2 χ d y =
      (χ (‖y‖ / d) - χ (‖y‖ / a)) • rieszKernel 2 y := by
  rw [regularisedKernel_of_pos ha, regularisedKernel_of_pos hd]
  rw [← sub_smul]
  congr 1
  ring

lemma m14_cutoff_difference_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a ≤ d) {y : Pos}
    (hy : 2 * d < ‖y‖) :
    regularisedKernel 2 χ a y - regularisedKernel 2 χ d y = 0 := by
  rw [m14_cutoff_difference_kernel_eq hχ ha hd y]
  have h1 : (2 : ℝ) ≤ ‖y‖ / d := by rw [le_div_iff₀ hd]; linarith
  have h2 : (2 : ℝ) ≤ ‖y‖ / a := by
    rw [le_div_iff₀ ha]
    have : ‖y‖ / d ≤ ‖y‖ / a := by
      exact div_le_div_of_nonneg_left (norm_nonneg _) ha had
    linarith
  rw [hχ.zero_of_mem_Ici h1, hχ.zero_of_mem_Ici h2, sub_self, zero_smul]

lemma m14_cutoff_difference_norm_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (y : Pos) :
    ‖regularisedKernel 2 χ a y - regularisedKernel 2 χ d y‖ ≤ ‖y‖ ^ (-2 : ℝ) := by
  rw [m14_cutoff_difference_kernel_eq hχ ha hd y, norm_smul]
  have h1 : ‖χ (‖y‖ / d) - χ (‖y‖ / a)‖ ≤ 1 := by
    have hχd : χ (‖y‖ / d) ∈ Set.Icc (0 : ℝ) 1 :=
      hχ.mem_Icc (div_nonneg (norm_nonneg _) hd.le)
    have hχa : χ (‖y‖ / a) ∈ Set.Icc (0 : ℝ) 1 :=
      hχ.mem_Icc (div_nonneg (norm_nonneg _) ha.le)
    rw [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [hχd.1, hχd.2, hχa.1, hχa.2]
  by_cases hy : y = 0
  · subst hy
    simp [rieszKernel_zero]
  · rw [norm_rieszKernel 2 hy]
    calc ‖χ (‖y‖ / d) - χ (‖y‖ / a)‖ * ‖y‖ ^ (-2 : ℝ)
        ≤ 1 * ‖y‖ ^ (-2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖y‖ ^ (-2 : ℝ) := one_mul _

lemma m14_cutoff_kernel_integral_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a ≤ d) :
    ∫ y : Pos, ‖regularisedKernel 2 χ a y - regularisedKernel 2 χ d y‖ ≤
      2 * m14CutoffCoreIntegral * d := by
  set q : Pos → ℝ := fun y => ‖regularisedKernel 2 χ a y - regularisedKernel 2 χ d y‖
  have hzero : ∀ y, y ∉ Metric.ball (0 : Pos) (2 * d) → q y = 0 := by
    intro y hy
    have hyn : 2 * d ≤ ‖y‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
      exact hy
    have hgt : 2 * d < ‖y‖ ∨ 2 * d = ‖y‖ := lt_or_eq_of_le hyn
    have hq : regularisedKernel 2 χ a y - regularisedKernel 2 χ d y = 0 := by
      rcases hgt with h | h
      · exact m14_cutoff_difference_zero hχ ha hd had h
      · rw [m14_cutoff_difference_kernel_eq hχ ha hd y]
        have h1 : ‖y‖ / d = 2 := by rw [← h]; field_simp [hd.ne']
        have h2 : (2 : ℝ) ≤ ‖y‖ / a := by
          rw [le_div_iff₀ ha]
          have : 2 * d = ‖y‖ := h
          linarith [mul_le_mul_of_nonneg_left had hd.le]
        rw [h1, hχ.zero_of_mem_Ici le_rfl, hχ.zero_of_mem_Ici h2, sub_self, zero_smul]
    simp [q, hq]
  have hEq : ∫ y : Pos, q y = ∫ y : Pos in Metric.ball (0 : Pos) (2 * d), q y := by
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hmeas_q : AEStronglyMeasurable q volume := by
    have hma : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha
    have hmd : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hχ hd
    exact (((hma.sub hmd).norm)).aestronglyMeasurable
  have hbdd_ball : IntegrableOn q (Metric.ball (0 : Pos) (2 * d)) volume := by
    have hR : 0 < 2 * d := by linarith
    refine (m14_ball_integrable_rpow hR).mono' hmeas_q.restrict (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact m14_cutoff_difference_norm_le hχ ha hd y
  rw [hEq]
  calc ∫ y : Pos in Metric.ball (0 : Pos) (2 * d), q y
      ≤ ∫ y : Pos in Metric.ball (0 : Pos) (2 * d), ‖y‖ ^ (-2 : ℝ) := by
        refine setIntegral_mono hbdd_ball (m14_ball_integrable_rpow (by linarith)) ?_
        intro y
        exact m14_cutoff_difference_norm_le hχ ha hd y
    _ = (2 * d) * m14CutoffCoreIntegral := m14_cutoff_ball_integral (2 * d) (by linarith)
    _ = 2 * m14CutoffCoreIntegral * d := by ring


end CutoffIntegral

/-! ## Pointwise bounds and integrability of the difference kernel pieces -/

section FieldDifference

variable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma m14_cutoff_difference_zero_of_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a ≤ d) {y : Pos}
    (hy : 2 * d ≤ ‖y‖) :
    regularisedKernel 2 χ a y - regularisedKernel 2 χ d y = 0 := by
  rcases lt_or_eq_of_le hy with h | h
  · exact m14_cutoff_difference_zero hχ ha hd had h
  · rw [m14_cutoff_difference_kernel_eq hχ ha hd y]
    have h1 : ‖y‖ / d = 2 := by rw [← h]; field_simp [hd.ne']
    have h2 : (2 : ℝ) ≤ ‖y‖ / a := by
      rw [le_div_iff₀ ha]
      have : 2 * d = ‖y‖ := h
      nlinarith [mul_le_mul_of_nonneg_left had hd.le]
    rw [h1, hχ.zero_of_mem_Ici le_rfl, hχ.zero_of_mem_Ici h2, sub_self, zero_smul]

lemma m14_cutoff_difference_norm_le_sup {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a ≤ d) (y : Pos) :
    ‖regularisedKernel 2 χ a y - regularisedKernel 2 χ d y‖ ≤ a ^ (-2 : ℝ) := by
  by_cases hy : ‖y‖ ≤ a
  · have h1 : regularisedKernel 2 χ a y = 0 :=
      regularisedKernel_eq_zero_of_norm_le hχ ha hy
    have h2 : regularisedKernel 2 χ d y = 0 :=
      regularisedKernel_eq_zero_of_norm_le hχ hd (hy.trans had)
    rw [h1, h2, sub_self, norm_zero]
    exact Real.rpow_nonneg ha.le _
  · push_neg at hy
    have h1 := m14_cutoff_difference_norm_le hχ ha hd y
    have h2 : ‖y‖ ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha (le_of_lt hy) (by norm_num)
    exact h1.trans h2

lemma m14_cutoff_shift_integrable {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a ≤ d) (x : Pos) :
    Integrable (fun y : Pos =>
      ‖regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y)‖) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * d))) :=
    isFiniteMeasure_restrict.2 (ne_of_lt Metric.isBounded_ball.measure_lt_top)
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      ‖regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y)‖) volume := by
    have hma : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha
    have hmd : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hχ hd
    have hc : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
    exact (((hma.comp hc).sub (hmd.comp hc)).norm).aestronglyMeasurable
  have hOn : IntegrableOn (fun y : Pos =>
      ‖regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y)‖)
      (Metric.ball x (2 * d)) volume := by
    refine Integrable.of_bound hmeas.restrict (a ^ (-2 : ℝ)) (Eventually.of_forall fun y => ?_)
    simpa only [norm_norm] using m14_cutoff_difference_norm_le_sup hχ ha hd had (x - y)
  refine hOn.integrable_of_forall_notMem_eq_zero ?_
  intro y hy
  have hyn : ¬ ‖x - y‖ < 2 * d := by
    intro hlt
    apply hy
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [norm_sub_rev] using hlt
  have hge : 2 * d ≤ ‖x - y‖ := le_of_not_gt hyn
  simp [m14_cutoff_difference_zero_of_le hχ ha hd had hge]

lemma m14_spatialDensity_bound_apply (hf : SoftProfileCoulomb T0 f) {Cρ : ℝ}
    (hCρ0 : 0 ≤ Cρ)
    (hCρ : ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (y : Pos) :
    |spatialDensity f t y| ≤ Cρ := by
  refine (hCρ t ht y).trans ?_
  have hbase : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by linarith
  have h2 : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖y‖])
  calc Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ Cρ * 1 :=
        mul_le_mul_of_nonneg_left h2 hCρ0
    _ = Cρ := mul_one _

lemma m14_regField_integrand_integrable (hf : SoftProfileCoulomb T0 f) {Cρ : ℝ}
    (hCρ0 : 0 ≤ Cρ)
    (hCρ : ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    Integrable (fun y : Pos =>
      spatialDensity f s y • regularisedKernel 2 χ R (x - y)) volume := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hbase : Integrable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos))
      (r := 4) (by norm_num [Pos])
    refine h.congr (Eventually.of_forall fun y => ?_)
    congr 1
    norm_num
  have hdom : Integrable (fun y : Pos => Cρ * R ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ))
      volume := hbase.const_mul _
  refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
  · have hρc : Continuous (fun y : Pos => spatialDensity f s y) :=
      soft_spatialDensity_continuous hf hs
    have hKmeas : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
    have hfun : Measurable (fun y : Pos => spatialDensity f s y •
        regularisedKernel 2 χ R (x - y)) :=
      hρc.measurable.smul (hKmeas.comp (measurable_const.sub measurable_id))
    exact hfun.aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (m14_spatialDensity_nonneg hf hs y)]
    have h1 : spatialDensity f s y ≤ Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
      have := hCρ s hs y
      rwa [abs_of_nonneg (m14_spatialDensity_nonneg hf hs y)] at this
    have h2 : ‖regularisedKernel 2 χ R (x - y)‖ ≤ R ^ (-2 : ℝ) :=
      pr_regKernel_bound hα hχ hR _
    calc spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖
        ≤ (Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) * R ^ (-2 : ℝ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCρ0 (Real.rpow_nonneg (by positivity) _))
      _ = Cρ * R ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by ring

lemma m14_regField_diff_bound (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hCρ : ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (had : a ≤ d)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    ‖regularisedRieszField 2 χ a f s x - regularisedRieszField 2 χ d f s x‖ ≤
      Cρ * (2 * m14CutoffCoreIntegral * d) := by
  have hIa := m14_regField_integrand_integrable hf hCρ0 hCρ hχ ha hs (x := x)
  have hId := m14_regField_integrand_integrable hf hCρ0 hCρ hχ hd hs (x := x)
  have hdiff : regularisedRieszField 2 χ a f s x - regularisedRieszField 2 χ d f s x =
      ∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y)) := by
    unfold regularisedRieszField
    rw [← integral_sub hIa hId]
    congr 1
    funext y
    rw [← smul_sub]
  rw [hdiff]
  set q : Pos → Pos := fun y => regularisedKernel 2 χ a y - regularisedKernel 2 χ d y with hq
  have hq_int : Integrable (fun y : Pos => Cρ * ‖q (x - y)‖) volume :=
    (m14_cutoff_shift_integrable hχ ha hd had x).const_mul Cρ
  have hρq_int : Integrable (fun y : Pos => spatialDensity f s y * ‖q (x - y)‖) volume := by
    refine hq_int.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have hρc : Continuous (fun y : Pos => spatialDensity f s y) :=
        soft_spatialDensity_continuous hf hs
      have hqmeas : Measurable (fun y : Pos => ‖q (x - y)‖) := by
        have hma : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha
        have hmd : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hχ hd
        have hc : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
        exact (((hma.comp hc).sub (hmd.comp hc)).norm)
      exact (hρc.measurable.mul hqmeas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (m14_spatialDensity_nonneg hf hs y)
        (norm_nonneg _))]
      have h1 : spatialDensity f s y ≤ Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
        have h := hCρ s hs y
        rwa [abs_of_nonneg (m14_spatialDensity_nonneg hf hs y)] at h
      -- Need `ρ * ‖q(x-y)‖ ≤ Cρ * ‖q(x-y)‖`? Not enough decay; use that q is supported
      -- away from large `y`: multiply by the decay factor of ρ.
      by_cases hsupp : 2 * d ≤ ‖x - y‖
      · have hzero : ‖q (x - y)‖ = 0 := by
          simp [q, m14_cutoff_difference_zero_of_le hχ ha hd had hsupp]
        simp [hzero]
      · push_neg at hsupp
        -- q is bounded by `a^{-2}` here, so `ρ * ‖q‖ ≤ Cρ * (1 + ‖y‖^2)^{-2} * a^{-2}`
        have hqsup := m14_cutoff_difference_norm_le_sup hχ ha hd had (x - y)
        have hbase_le : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
          have hpos : 0 < 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
            Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖y‖])
        -- direct: ρ * ‖q‖ ≤ (Cρ * decay) * ‖q‖ ≤ Cρ * decay * a^{-2}
        have hρle := h1
        have hnq : 0 ≤ ‖q (x - y)‖ := norm_nonneg _
        calc spatialDensity f s y * ‖q (x - y)‖
            ≤ (Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) * ‖q (x - y)‖ :=
              mul_le_mul_of_nonneg_right hρle hnq
          _ ≤ Cρ * ‖q (x - y)‖ := by
              have hdec : Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ Cρ := by
                simpa using mul_le_mul_of_nonneg_left hbase_le hCρ0
              exact mul_le_mul_of_nonneg_right hdec hnq
  -- Now bound the integral
  have hstep : ‖∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))‖ ≤
      ∫ y : Pos, spatialDensity f s y * ‖q (x - y)‖ := by
    calc ‖∫ y : Pos, spatialDensity f s y •
          (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))‖
        ≤ ∫ y : Pos, ‖spatialDensity f s y •
            (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y : Pos, spatialDensity f s y * ‖q (x - y)‖ := by
          congr 1; funext y
          rw [norm_smul, Real.norm_of_nonneg (m14_spatialDensity_nonneg hf hs y)]
  have hmono : ∫ y : Pos, spatialDensity f s y * ‖q (x - y)‖ ≤
      ∫ y : Pos, Cρ * ‖q (x - y)‖ := by
    refine integral_mono hρq_int hq_int ?_
    intro y
    have h1 : spatialDensity f s y ≤ Cρ := by
      have h := m14_spatialDensity_bound_apply hf hCρ0 hCρ hs y
      rwa [abs_of_nonneg (m14_spatialDensity_nonneg hf hs y)] at h
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have htrans : ∫ y : Pos, Cρ * ‖q (x - y)‖ = Cρ * ∫ y : Pos, ‖q y‖ := by
    rw [integral_const_mul]
    congr 1
    exact integral_sub_left_eq_self (fun z : Pos => ‖q z‖) volume x
  have hcut := m14_cutoff_kernel_integral_le hχ ha hd had
  calc ‖∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))‖
      ≤ ∫ y : Pos, spatialDensity f s y * ‖q (x - y)‖ := hstep
    _ ≤ ∫ y : Pos, Cρ * ‖q (x - y)‖ := hmono
    _ = Cρ * ∫ y : Pos, ‖q y‖ := htrans
    _ ≤ Cρ * (2 * m14CutoffCoreIntegral * d) :=
        mul_le_mul_of_nonneg_left (by simpa [q] using hcut) hCρ0

end FieldDifference

/-! ## Mass and row/column `L¹` bounds of the difference kernel -/

section RowColBounds

lemma m14CutoffCoreIntegral_nonneg : 0 ≤ m14CutoffCoreIntegral := by
  unfold m14CutoffCoreIntegral
  exact integral_nonneg fun u => Real.rpow_nonneg (norm_nonneg u) _

lemma m14_vlasov_mass_one {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∫ z : Phase, f t z = 1 := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  have hprob : IsProbabilityMeasure (vlasovMeasure f t) := by
    rw [← (hΦ.pushes_measure t ht).map_eq]; infer_instance
  have hI := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t :=
    Eventually.of_forall fun z => (SoftProfileCoulomb.positive_at hf ht z).le
  have h1 : (vlasovMeasure f t) Set.univ = ENNReal.ofReal (∫ z : Phase, f t z) := by
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
  have h2 : (vlasovMeasure f t) Set.univ = 1 := hprob.measure_univ
  rw [h2] at h1
  exact ENNReal.ofReal_eq_one.mp h1.symm

lemma m14_truncationScale_le {σ : ℝ} (hσ6 : σ < 1 / 6) {N : ℕ} (hN : 1 ≤ N) :
    softTruncationScale N ≤ softCutoffScale σ N := by
  unfold softTruncationScale softCutoffScale
  have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

end RowColBounds

section RowBound

lemma m14_integral_phase_fst_factor {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {g : Pos → ℝ}
    (hInt : Integrable (fun z : Phase => f s z * g z.1) volume) :
    ∫ z : Phase, f s z * g z.1 ∂volume =
      ∫ x : Pos, spatialDensity f s x * g x ∂volume := by
  have hint : Integrable (fun z : Phase => f s z * g z.1)
      ((volume : Measure Pos).prod volume) := by
    simpa [Measure.volume_eq_prod] using hInt
  rw [Measure.volume_eq_prod]
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ∫ y : Pos, f s (x, y) * g x = spatialDensity f s x * g x
  rw [integral_mul_const]
  rfl

lemma m14_spatialDensity_mul_cutoff_integral_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {Cρ0 : ℝ} (hCρ00 : 0 ≤ Cρ0)
    (hCρ : ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ0 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (had : a ≤ d)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x₁ : Pos) :
    ∫ x' : Pos, spatialDensity f s x' *
      ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖ ≤
      Cρ0 * (2 * m14CutoffCoreIntegral * d) := by
  have hqd : Integrable (fun x' : Pos =>
      ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖) volume :=
    m14_cutoff_shift_integrable hχ ha hd had x₁
  have hCq_int : Integrable (fun x' : Pos => Cρ0 *
      ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖) volume :=
    hqd.const_mul Cρ0
  have hρq_int : Integrable (fun x' : Pos => spatialDensity f s x' *
      ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖) volume := by
    refine hCq_int.mono' ?_ (Eventually.of_forall fun x' => ?_)
    · have hρc : Continuous (fun x' : Pos => spatialDensity f s x') :=
        soft_spatialDensity_continuous hf hs
      have hqmeas : Measurable (fun x' : Pos =>
          ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖) := by
        have hma : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha
        have hmd : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hχ hd
        have hc : Measurable (fun x' : Pos => x₁ - x') := measurable_const.sub measurable_id
        exact (((hma.comp hc).sub (hmd.comp hc)).norm)
      exact (hρc.measurable.mul hqmeas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (m14_spatialDensity_nonneg hf hs x')
        (norm_nonneg _))]
      have h1 : spatialDensity f s x' ≤ Cρ0 := by
        have h := m14_spatialDensity_bound_apply hf hCρ00 hCρ hs x'
        rwa [abs_of_nonneg (m14_spatialDensity_nonneg hf hs x')] at h
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hmono : ∫ x' : Pos, spatialDensity f s x' *
        ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖ ≤
      ∫ x' : Pos, Cρ0 *
        ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖ := by
    refine integral_mono hρq_int hCq_int fun x' => ?_
    have h1 : spatialDensity f s x' ≤ Cρ0 := by
      have h := m14_spatialDensity_bound_apply hf hCρ00 hCρ hs x'
      rwa [abs_of_nonneg (m14_spatialDensity_nonneg hf hs x')] at h
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have htrans : ∫ x' : Pos, Cρ0 *
        ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖ =
      Cρ0 * ∫ x' : Pos,
        ‖regularisedKernel 2 χ a x' - regularisedKernel 2 χ d x'‖ := by
    rw [integral_const_mul]
    congr 1
    exact integral_sub_left_eq_self
      (fun x' : Pos => ‖regularisedKernel 2 χ a x' - regularisedKernel 2 χ d x'‖) volume x₁
  have hcut := m14_cutoff_kernel_integral_le hχ ha hd had
  calc ∫ x' : Pos, spatialDensity f s x' *
        ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖
      ≤ ∫ x' : Pos, Cρ0 *
        ‖regularisedKernel 2 χ a (x₁ - x') - regularisedKernel 2 χ d (x₁ - x')‖ := hmono
    _ = Cρ0 * ∫ x' : Pos,
        ‖regularisedKernel 2 χ a x' - regularisedKernel 2 χ d x'‖ := htrans
    _ ≤ Cρ0 * (2 * m14CutoffCoreIntegral * d) :=
        mul_le_mul_of_nonneg_left hcut hCρ00

end RowBound

section RowLintegral

lemma m14_regLinearised_diff_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {B : ℝ} (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B) (w w' : Phase) :
    ‖regularisedLinearisedKernel 2 χ a f s w w' -
        regularisedLinearisedKernel 2 χ d f s w w'‖ ≤
      B * (‖regularisedKernel 2 χ a (position w - position w') -
            regularisedKernel 2 χ d (position w - position w')‖ +
          ‖regularisedRieszField 2 χ a f s (position w) -
            regularisedRieszField 2 χ d f s (position w)‖) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB w)
  unfold regularisedLinearisedKernel regularisedForceKernel
  have hsub : (regularisedKernel 2 χ a (position w - position w') -
        regularisedRieszField 2 χ a f s (position w)) -
      (regularisedKernel 2 χ d (position w - position w') -
        regularisedRieszField 2 χ d f s (position w)) =
      (regularisedKernel 2 χ a (position w - position w') -
        regularisedKernel 2 χ d (position w - position w')) -
      (regularisedRieszField 2 χ a f s (position w) -
        regularisedRieszField 2 χ d f s (position w)) := by abel
  rw [← inner_sub_right, hsub]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine mul_le_mul (hB w) ?_ (norm_nonneg _) hB0
  exact norm_sub_le _ _

lemma m14_projectionDifferenceKernel_row_lintegral
    {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6)
    (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ N : ℕ, 2 ≤ N → ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
        ∫⁻ z', ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal (Cq * softCutoffScale σ N) := by
  obtain ⟨B, hB0, hB⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ0, hCρ00, hCρ⟩ := soft_spatialDensity_bound hf.regularity
  refine ⟨4 * B * Cρ0 * m14CutoffCoreIntegral, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) hCρ00)
      m14CutoffCoreIntegral_nonneg
  intro N hN s hs z
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) := by
    rw [← (hΦ.pushes_measure s hs).map_eq]; infer_instance
  let a : ℝ := softTruncationScale N
  let d : ℝ := softCutoffScale σ N
  have ha0 : 0 < a := softTruncationScale_pos (by omega)
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  have had : a ≤ d := m14_truncationScale_le hσ6 (by omega)
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  -- Step 1: change variable z' = Φ 0 s z'₁ under μ₀
  have hgm : Measurable (fun z' : Phase =>
      ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ) :=
    ((m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hs).comp
      (measurable_const.prodMk measurable_id)).enorm
  have hmap := hΦ.pushes_measure_backward s hs
  have hchange : ∫⁻ z', ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0)
      = ∫⁻ z' : Phase, ‖projectionDifferenceKernel χ f Φ σ N s z (Φ 0 s z')‖ₑ
          ∂(vlasovMeasure f s) := by
    rw [← hmap.map_eq]
    exact lintegral_map (f := fun z' => ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ)
      (g := Φ 0 s) hgm hmap.measurable
  rw [hchange]
  -- Step 2: expand ν_s = f_s dvolume
  have hgm2 : Measurable (fun z' : Phase =>
      ‖projectionDifferenceKernel χ f Φ σ N s z (Φ 0 s z')‖ₑ) :=
    hgm.comp hmap.measurable
  rw [vlasovMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (m14_density_measurable hf hs) hgm2]
  -- Step 3: pointwise expression in physical variables
  set z₁ : Phase := Φ s 0 z with hz₁
  let e : ℝ := ‖regularisedRieszField 2 χ a f s (position z₁) -
    regularisedRieszField 2 χ d f s (position z₁)‖
  have hQcomp : ∀ z' : Phase,
      projectionDifferenceKernel χ f Φ σ N s z (Φ 0 s z') =
        regularisedLinearisedKernel 2 χ a f s z₁ z' -
          regularisedLinearisedKernel 2 χ d f s z₁ z' := by
    intro z'
    have hcomp : Φ s 0 (Φ 0 s z') = z' := by
      have h1 := hΦ.composition s hs 0 h0 s hs z'
      rw [h1, hΦ.identity s hs z']
    dsimp only [projectionDifferenceKernel, regularisedPulledBackKernel, hz₁, a, d]
    rw [hcomp]
  let qn : Phase → ℝ := fun z' =>
    ‖regularisedKernel 2 χ a (position z₁ - position z') -
      regularisedKernel 2 χ d (position z₁ - position z')‖
  have hpoint : ∀ z' : Phase,
      ‖regularisedLinearisedKernel 2 χ a f s z₁ z' -
          regularisedLinearisedKernel 2 χ d f s z₁ z'‖ ≤ B * (qn z' + e) := by
    intro z'
    have h := m14_regLinearised_diff_bound hf hχ ha0 hd0 hs (hB s hs) z₁ z'
    have heq : ‖regularisedRieszField 2 χ a f s (position z₁) -
        regularisedRieszField 2 χ d f s (position z₁)‖ = e := rfl
    rwa [heq] at h
  let H : Phase → ℝ := fun z' => f s z' * (B * (qn z' + e))
  have hlin_le : ∫⁻ z' : Phase, (ENNReal.ofReal (f s z') *
        ‖projectionDifferenceKernel χ f Φ σ N s z (Φ 0 s z')‖ₑ) ∂volume
      ≤ ∫⁻ z' : Phase, ENNReal.ofReal (H z') ∂volume := by
    refine lintegral_mono fun z' => ?_
    rw [hQcomp z']
    rw [← ofReal_norm]
    have hfz0 : 0 ≤ f s z' := (SoftProfileCoulomb.positive_at hf hs z').le
    rw [← ENNReal.ofReal_mul hfz0]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (hpoint z') hfz0
  -- integrability and nonnegativity of the majorant `H`
  have hq_bound : ∀ z' : Phase, qn z' ≤ a ^ (-2 : ℝ) := by
    intro z'
    exact m14_cutoff_difference_norm_le_sup hχ ha0 hd0 had (position z₁ - position z')
  have hq_meas : Measurable qn := by
    have hma : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha0
    have hmd : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hχ hd0
    have hcont : Continuous (fun z' : Phase => position z₁ - position z') :=
      continuous_const.sub continuous_fst
    exact (((hma.comp hcont.measurable).sub (hmd.comp hcont.measurable)).norm)
  have hg_aesm : AEStronglyMeasurable (fun z' : Phase => B * (qn z' + e)) volume :=
    (measurable_const.mul (hq_meas.add measurable_const)).aestronglyMeasurable
  have hH_int : Integrable H volume := by
    have hg_bdd : ∀ z' : Phase, ‖B * (qn z' + e)‖ ≤ B * (a ^ (-2 : ℝ) + e) := by
      intro z'
      have h1 : 0 ≤ qn z' := norm_nonneg _
      have h2 : 0 ≤ e := norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB0 (add_nonneg h1 h2))]
      exact mul_le_mul_of_nonneg_left (add_le_add (hq_bound z') le_rfl) hB0
    have hbdd := (hf.classical.integrable s hs).bdd_mul (f := fun z' : Phase => B * (qn z' + e))
      hg_aesm (Eventually.of_forall fun z' => hg_bdd z')
    refine hbdd.congr (Eventually.of_forall fun z' => ?_)
    simp only [H]
    ring
  have hH_nn : ∀ z' : Phase, 0 ≤ H z' := by
    intro z'
    exact mul_nonneg (SoftProfileCoulomb.positive_at hf hs z').le
      (mul_nonneg hB0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hH_eq : ∫⁻ z' : Phase, ENNReal.ofReal (H z') ∂volume =
      ENNReal.ofReal (∫ z' : Phase, H z' ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hH_int (Eventually.of_forall hH_nn)).symm
  -- split and bound the real integral
  let gpos : Pos → ℝ := fun x' =>
    ‖regularisedKernel 2 χ a (position z₁ - x') -
      regularisedKernel 2 χ d (position z₁ - x')‖
  have hqn_eq : qn = fun z' : Phase => gpos z'.1 := by
    funext z'; simp [qn, gpos, position]
  have hH1_int : Integrable (fun z' : Phase => B * (f s z' * qn z')) volume := by
    have hb := (hf.classical.integrable s hs).bdd_mul (f := qn) hq_meas.aestronglyMeasurable
      (Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hq_bound z')
    refine (hb.const_mul B).congr (Eventually.of_forall fun z' => ?_)
    ring
  have hH2_int : Integrable (fun z' : Phase => B * e * f s z') volume :=
    (hf.classical.integrable s hs).const_mul (B * e)
  have hInt_split : ∫ z' : Phase, H z' ∂volume =
      ∫ z' : Phase, B * (f s z' * qn z') ∂volume +
        ∫ z' : Phase, B * e * f s z' ∂volume := by
    rw [← integral_add hH1_int hH2_int]
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    simp only [H]
    ring
  have hFirst : ∫ z' : Phase, B * (f s z' * qn z') ∂volume ≤
      B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have hIntF : Integrable (fun z' : Phase => f s z' * gpos z'.1) volume := by
      have hgb : ∀ x' : Pos, ‖gpos x'‖ ≤ a ^ (-2 : ℝ) := by
        intro x'
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact m14_cutoff_difference_norm_le_sup hχ ha0 hd0 had (position z₁ - x')
      have hgm' : AEStronglyMeasurable (fun z' : Phase => gpos z'.1) volume := by
        rw [← hqn_eq]; exact hq_meas.aestronglyMeasurable
      have hb := (hf.classical.integrable s hs).bdd_mul (f := fun z' : Phase => gpos z'.1)
        hgm' (Eventually.of_forall fun z' => hgb z'.1)
      refine hb.congr (Eventually.of_forall fun z' => ?_)
      ring
    have hfub := m14_integral_phase_fst_factor hf hs hIntF
    calc ∫ z' : Phase, f s z' * qn z'
        = ∫ z' : Phase, f s z' * gpos z'.1 := by rw [hqn_eq]
      _ = ∫ x' : Pos, spatialDensity f s x' * gpos x' := hfub
      _ ≤ Cρ0 * (2 * m14CutoffCoreIntegral * d) :=
          m14_spatialDensity_mul_cutoff_integral_bound hf hCρ00 hCρ hχ ha0 hd0 had hs
            (position z₁)
  have hSecond : ∫ z' : Phase, B * e * f s z' ∂volume ≤
      B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) := by
    rw [integral_const_mul, m14_vlasov_mass_one hf hΦ hT0 hs, mul_one]
    have hE := m14_regField_diff_bound hf hΦ hT0 hCρ00 hCρ hχ ha0 hd0 had hs
      (position z₁)
    exact mul_le_mul_of_nonneg_left hE hB0
  have hCq_d : 4 * B * Cρ0 * m14CutoffCoreIntegral * d =
      2 * (B * (Cρ0 * (2 * m14CutoffCoreIntegral * d))) := by ring
  have hmain : ∫ z' : Phase, H z' ∂volume ≤
      4 * B * Cρ0 * m14CutoffCoreIntegral * d := by
    rw [hInt_split, hCq_d]
    calc (∫ z' : Phase, B * (f s z' * qn z')) + ∫ z' : Phase, B * e * f s z'
        ≤ B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) +
            B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) := add_le_add hFirst hSecond
      _ = 2 * (B * (Cρ0 * (2 * m14CutoffCoreIntegral * d))) := by ring
  calc ∫⁻ z' : Phase, (ENNReal.ofReal (f s z') *
        ‖projectionDifferenceKernel χ f Φ σ N s z (Φ 0 s z')‖ₑ) ∂volume
      ≤ ∫⁻ z' : Phase, ENNReal.ofReal (H z') ∂volume := hlin_le
    _ = ENNReal.ofReal (∫ z' : Phase, H z' ∂volume) := hH_eq
    _ ≤ ENNReal.ofReal (4 * B * Cρ0 * m14CutoffCoreIntegral * d) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal ((4 * B * Cρ0 * m14CutoffCoreIntegral) * softCutoffScale σ N) := by
        congr 1

end RowLintegral

section ColumnLintegral

lemma m14_regularisedKernel_neg {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (x : Pos) :
    regularisedKernel 2 χ R (-x) = -regularisedKernel 2 χ R x := by
  rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos hR, norm_neg, rieszKernel_neg,
    smul_neg]

lemma m14_projectionDifferenceKernel_column_lintegral
    {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6)
    (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ N : ℕ, 2 ≤ N → ∀ s ∈ softTimeInterval T0, ∀ z' : Phase,
        ∫⁻ z, ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal (Cq * softCutoffScale σ N) := by
  obtain ⟨B, hB0, hB⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ0, hCρ00, hCρ⟩ := soft_spatialDensity_bound hf.regularity
  refine ⟨4 * B * Cρ0 * m14CutoffCoreIntegral, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) hCρ00)
      m14CutoffCoreIntegral_nonneg
  intro N hN s hs z'
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) := by
    rw [← (hΦ.pushes_measure s hs).map_eq]; infer_instance
  let a : ℝ := softTruncationScale N
  let d : ℝ := softCutoffScale σ N
  have ha0 : 0 < a := softTruncationScale_pos (by omega)
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  have had : a ≤ d := m14_truncationScale_le hσ6 (by omega)
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  -- change variable z = Φ 0 s z₁
  have hgm : Measurable (fun z : Phase =>
      ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ) :=
    ((m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hs).comp
      (measurable_id.prodMk measurable_const)).enorm
  have hmap := hΦ.pushes_measure_backward s hs
  have hchange : ∫⁻ z, ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ ∂(vlasovMeasure f 0)
      = ∫⁻ z₁ : Phase, ‖projectionDifferenceKernel χ f Φ σ N s (Φ 0 s z₁) z'‖ₑ
          ∂(vlasovMeasure f s) := by
    rw [← hmap.map_eq]
    exact lintegral_map (f := fun z => ‖projectionDifferenceKernel χ f Φ σ N s z z'‖ₑ)
      (g := Φ 0 s) hgm hmap.measurable
  rw [hchange]
  have hgm2 : Measurable (fun z₁ : Phase =>
      ‖projectionDifferenceKernel χ f Φ σ N s (Φ 0 s z₁) z'‖ₑ) :=
    hgm.comp hmap.measurable
  rw [vlasovMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (m14_density_measurable hf hs) hgm2]
  -- physical expression
  set z₁' : Phase := Φ s 0 z' with hz₁'
  let e0 : ℝ := Cρ0 * (2 * m14CutoffCoreIntegral * d)
  have hQcomp : ∀ z₁ : Phase,
      projectionDifferenceKernel χ f Φ σ N s (Φ 0 s z₁) z' =
        regularisedLinearisedKernel 2 χ a f s z₁ z₁' -
          regularisedLinearisedKernel 2 χ d f s z₁ z₁' := by
    intro z₁
    have hcomp : Φ s 0 (Φ 0 s z₁) = z₁ := by
      have h1 := hΦ.composition s hs 0 h0 s hs z₁
      rw [h1, hΦ.identity s hs z₁]
    dsimp only [projectionDifferenceKernel, regularisedPulledBackKernel, hz₁', a, d]
    rw [hcomp]
  let qn : Phase → ℝ := fun z₁ =>
    ‖regularisedKernel 2 χ a (position z₁ - position z₁') -
      regularisedKernel 2 χ d (position z₁ - position z₁')‖
  have hpoint : ∀ z₁ : Phase,
      ‖regularisedLinearisedKernel 2 χ a f s z₁ z₁' -
          regularisedLinearisedKernel 2 χ d f s z₁ z₁'‖ ≤ B * (qn z₁ + e0) := by
    intro z₁
    have h := m14_regLinearised_diff_bound hf hχ ha0 hd0 hs (hB s hs) z₁ z₁'
    have hE := m14_regField_diff_bound hf hΦ hT0 hCρ00 hCρ hχ ha0 hd0 had hs
      (position z₁)
    have he0 : ‖regularisedRieszField 2 χ a f s (position z₁) -
        regularisedRieszField 2 χ d f s (position z₁)‖ ≤ e0 := hE
    have hsum : qn z₁ + ‖regularisedRieszField 2 χ a f s (position z₁) -
        regularisedRieszField 2 χ d f s (position z₁)‖ ≤ qn z₁ + e0 := by
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left hsum hB0)
  let H : Phase → ℝ := fun z₁ => f s z₁ * (B * (qn z₁ + e0))
  have hlin_le : ∫⁻ z₁ : Phase, (ENNReal.ofReal (f s z₁) *
        ‖projectionDifferenceKernel χ f Φ σ N s (Φ 0 s z₁) z'‖ₑ) ∂volume
      ≤ ∫⁻ z₁ : Phase, ENNReal.ofReal (H z₁) ∂volume := by
    refine lintegral_mono fun z₁ => ?_
    rw [hQcomp z₁]
    rw [← ofReal_norm]
    have hfz0 : 0 ≤ f s z₁ := (SoftProfileCoulomb.positive_at hf hs z₁).le
    rw [← ENNReal.ofReal_mul hfz0]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (hpoint z₁) hfz0
  have hq_bound : ∀ z₁ : Phase, qn z₁ ≤ a ^ (-2 : ℝ) := by
    intro z₁
    exact m14_cutoff_difference_norm_le_sup hχ ha0 hd0 had (position z₁ - position z₁')
  have hq_meas : Measurable qn := by
    have hma : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha0
    have hmd : Measurable (regularisedKernel 2 χ d) := pr_regKernel_measurable hχ hd0
    have hcont : Continuous (fun z₁ : Phase => position z₁ - position z₁') :=
      continuous_fst.sub continuous_const
    exact (((hma.comp hcont.measurable).sub (hmd.comp hcont.measurable)).norm)
  have hg_aesm : AEStronglyMeasurable (fun z₁ : Phase => B * (qn z₁ + e0)) volume :=
    (measurable_const.mul (hq_meas.add measurable_const)).aestronglyMeasurable
  have hH_int : Integrable H volume := by
    have hg_bdd : ∀ z₁ : Phase, ‖B * (qn z₁ + e0)‖ ≤ B * (a ^ (-2 : ℝ) + e0) := by
      intro z₁
      have h1 : 0 ≤ qn z₁ := norm_nonneg _
      have h2 : 0 ≤ e0 := mul_nonneg hCρ00
        (mul_nonneg (mul_nonneg (by norm_num) m14CutoffCoreIntegral_nonneg) hd0.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB0 (add_nonneg h1 h2))]
      exact mul_le_mul_of_nonneg_left (add_le_add (hq_bound z₁) le_rfl) hB0
    have hbdd := (hf.classical.integrable s hs).bdd_mul
      (f := fun z₁ : Phase => B * (qn z₁ + e0)) hg_aesm
      (Eventually.of_forall fun z₁ => hg_bdd z₁)
    refine hbdd.congr (Eventually.of_forall fun z₁ => ?_)
    simp only [H]; ring
  have hH_nn : ∀ z₁ : Phase, 0 ≤ H z₁ := by
    intro z₁
    exact mul_nonneg (SoftProfileCoulomb.positive_at hf hs z₁).le
      (mul_nonneg hB0 (add_nonneg (norm_nonneg _)
        (mul_nonneg hCρ00 (mul_nonneg (mul_nonneg (by norm_num)
          m14CutoffCoreIntegral_nonneg) hd0.le))))
  have hH_eq : ∫⁻ z₁ : Phase, ENNReal.ofReal (H z₁) ∂volume =
      ENNReal.ofReal (∫ z₁ : Phase, H z₁ ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hH_int (Eventually.of_forall hH_nn)).symm
  let gpos : Pos → ℝ := fun x =>
    ‖regularisedKernel 2 χ a (x - position z₁') -
      regularisedKernel 2 χ d (x - position z₁')‖
  have hqn_eq : qn = fun z₁ : Phase => gpos z₁.1 := by
    funext z₁; simp [qn, gpos, position]
  have hH1_int : Integrable (fun z₁ : Phase => B * (f s z₁ * qn z₁)) volume := by
    have hb := (hf.classical.integrable s hs).bdd_mul (f := qn) hq_meas.aestronglyMeasurable
      (Eventually.of_forall fun z₁ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hq_bound z₁)
    refine (hb.const_mul B).congr (Eventually.of_forall fun z₁ => ?_)
    ring
  have hH2_int : Integrable (fun z₁ : Phase => B * e0 * f s z₁) volume :=
    (hf.classical.integrable s hs).const_mul (B * e0)
  have hInt_split : ∫ z₁ : Phase, H z₁ ∂volume =
      ∫ z₁ : Phase, B * (f s z₁ * qn z₁) ∂volume +
        ∫ z₁ : Phase, B * e0 * f s z₁ ∂volume := by
    rw [← integral_add hH1_int hH2_int]
    refine integral_congr_ae (Eventually.of_forall fun z₁ => ?_)
    simp only [H]; ring
  have hFirst : ∫ z₁ : Phase, B * (f s z₁ * qn z₁) ∂volume ≤
      B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have hIntF : Integrable (fun z₁ : Phase => f s z₁ * gpos z₁.1) volume := by
      have hgb : ∀ x : Pos, ‖gpos x‖ ≤ a ^ (-2 : ℝ) := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact m14_cutoff_difference_norm_le_sup hχ ha0 hd0 had (x - position z₁')
      have hgm' : AEStronglyMeasurable (fun z₁ : Phase => gpos z₁.1) volume := by
        rw [← hqn_eq]; exact hq_meas.aestronglyMeasurable
      have hb := (hf.classical.integrable s hs).bdd_mul (f := fun z₁ : Phase => gpos z₁.1)
        hgm' (Eventually.of_forall fun z₁ => hgb z₁.1)
      refine hb.congr (Eventually.of_forall fun z₁ => ?_)
      ring
    have hfub := m14_integral_phase_fst_factor hf hs hIntF
    have hg_eq : ∀ x : Pos, gpos x =
        ‖regularisedKernel 2 χ a (position z₁' - x) -
          regularisedKernel 2 χ d (position z₁' - x)‖ := by
      intro x
      have hodd : (regularisedKernel 2 χ a (x - position z₁') -
          regularisedKernel 2 χ d (x - position z₁')) =
          -(regularisedKernel 2 χ a (position z₁' - x) -
            regularisedKernel 2 χ d (position z₁' - x)) := by
        have hx1 : position z₁' - x = -(x - position z₁') := by abel
        rw [hx1, m14_regularisedKernel_neg ha0, m14_regularisedKernel_neg hd0]
        abel
      simp only [gpos]
      rw [hodd, norm_neg]
    calc ∫ z₁ : Phase, f s z₁ * qn z₁
        = ∫ z₁ : Phase, f s z₁ * gpos z₁.1 := by rw [hqn_eq]
      _ = ∫ x : Pos, spatialDensity f s x * gpos x := hfub
      _ = ∫ x : Pos, spatialDensity f s x *
            ‖regularisedKernel 2 χ a (position z₁' - x) -
              regularisedKernel 2 χ d (position z₁' - x)‖ := by
          congr 1; funext x; rw [hg_eq x]
      _ ≤ Cρ0 * (2 * m14CutoffCoreIntegral * d) :=
          m14_spatialDensity_mul_cutoff_integral_bound hf hCρ00 hCρ hχ ha0 hd0 had hs
            (position z₁')
  have hSecond : ∫ z₁ : Phase, B * e0 * f s z₁ ∂volume ≤
      B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) := by
    rw [integral_const_mul, m14_vlasov_mass_one hf hΦ hT0 hs, mul_one]
  have hCq_d : 4 * B * Cρ0 * m14CutoffCoreIntegral * d =
      2 * (B * (Cρ0 * (2 * m14CutoffCoreIntegral * d))) := by ring
  have hmain : ∫ z₁ : Phase, H z₁ ∂volume ≤
      4 * B * Cρ0 * m14CutoffCoreIntegral * d := by
    rw [hInt_split, hCq_d]
    calc (∫ z₁ : Phase, B * (f s z₁ * qn z₁)) + ∫ z₁ : Phase, B * e0 * f s z₁
        ≤ B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) +
            B * (Cρ0 * (2 * m14CutoffCoreIntegral * d)) := add_le_add hFirst hSecond
      _ = 2 * (B * (Cρ0 * (2 * m14CutoffCoreIntegral * d))) := by ring
  calc ∫⁻ z₁ : Phase, (ENNReal.ofReal (f s z₁) *
        ‖projectionDifferenceKernel χ f Φ σ N s (Φ 0 s z₁) z'‖ₑ) ∂volume
      ≤ ∫⁻ z₁ : Phase, ENNReal.ofReal (H z₁) ∂volume := hlin_le
    _ = ENNReal.ofReal (∫ z₁ : Phase, H z₁ ∂volume) := hH_eq
    _ ≤ ENNReal.ofReal (4 * B * Cρ0 * m14CutoffCoreIntegral * d) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal ((4 * B * Cρ0 * m14CutoffCoreIntegral) * softCutoffScale σ N) := by
        congr 1

end ColumnLintegral

section FinalReduction

/-- **Projection bound with a single analytic input.**  All kernel
estimates for `T^a - T^d` are proved above; the only remaining hypothesis is
the Hilbert–Schmidt bound `‖P^d_{s,t}‖_HS = O(√ℓ_N)` on the regularised
projection operator `P^d_{s,t} = I - (U^d_{t,s})^* U^d_{t,s}`. -/
theorem exactCoulomb_projection_bound_of_hs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P N s t) (P_R (Ud N) s t))
    (hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => P N s t p.1 p.2))
    (hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |P N s t z z'| ≤ CP / softCutoffScale σ N)
    (hPHS : ExactCoulombProjectionHSBound (σ := σ) (f := f) P Ud T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
          (fun z z' =>
            kernelComposition (vlasovMeasure f 0) (P N s t)
                (projectionDifferenceKernel χ f Φ σ N s) z z' +
              kernelComposition (vlasovMeasure f 0)
                (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
                (P N s t) z z'))
          ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  obtain ⟨Cq1, hCq10, hrow⟩ :=
    m14_projectionDifferenceKernel_row_lintegral hσ0 hσ6 hχ hT0 hf hΦ (σ := σ)
  obtain ⟨Cq2, hCq20, hcol⟩ :=
    m14_projectionDifferenceKernel_column_lintegral hσ0 hσ6 hχ hT0 hf hΦ (σ := σ)
  refine exactCoulomb_projection_bound_of_lintegral_inputs hTpos hT hσ0 hT0 hχ hf hΦ
    P Ud hPrep hPcont hPbdd hPHS ?_ ?_
  · refine ⟨Cq1, hCq10, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    intro s hs
    have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
    exact Eventually.of_forall fun z => hrow N hN s hsT0 z
  · refine ⟨Cq2, hCq20, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    intro s hs
    have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
    exact Eventually.of_forall fun z' => hcol N hN s hsT0 z'

end FinalReduction

/-! ## Reduction of the Hilbert–Schmidt input to the propagator `U^d - 1` -/

section PropagatorInput

/-- Uniform operator-norm bound on the regularised propagator `U^d_{t,s}`. -/
def ExactCoulombPropagatorOpBound {f : ℝ → Phase → ℝ}
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (T : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Ud N t s‖ ≤ M

/-- Hilbert–Schmidt bound `‖U^d_{t,s} - 1‖_HS = O(√ℓ_N)` on the regularised
propagator (the regularised form of `eq:U`). -/
def ExactCoulombPropagatorHSBound {f : ℝ → Phase → ℝ}
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (σ : ℝ) (T : ℝ) : Prop :=
  ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ h : IsHilbertSchmidt (Ud N t s - 1),
        hsNorm (Ud N t s - 1) h ≤ Cu * Real.sqrt (softLogScale σ N)

theorem hsNorm_neg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) :
    hsNorm (-X) (hl_isHilbertSchmidt_neg hX) = hsNorm X hX := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  rw [← hl_norm_eq_hsNorm e (hl_isHilbertSchmidt_neg hX), ← hl_norm_eq_hsNorm e hX,
    hl_neg hX e, norm_neg]

theorem m14_hsNorm_adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : E →L[ℝ] E} (hX : IsHilbertSchmidt X) :
    hsNorm (ContinuousLinearMap.adjoint X) (hl_isHilbertSchmidt_adjoint hX) =
      hsNorm X hX := by
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  rw [← hl_norm_eq_hsNorm e (hl_isHilbertSchmidt_adjoint hX), ← hl_norm_eq_hsNorm e hX]
  have h2 : ‖hlJ e (ContinuousLinearMap.adjoint X)‖ ^ 2 = ‖hlJ e X‖ ^ 2 :=
    hl_norm_sq_adjoint hX e
  calc ‖hlJ e (ContinuousLinearMap.adjoint X)‖
      = Real.sqrt (‖hlJ e (ContinuousLinearMap.adjoint X)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖hlJ e X‖ ^ 2) := by rw [h2]
    _ = ‖hlJ e X‖ := Real.sqrt_sq (norm_nonneg _)

/-- Algebraic identity `1 - U† U = -(V + V† + V† V)` with `V = U - 1`. -/
lemma m14_one_sub_adjoint_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) :
    (1 : E →L[ℝ] E) - (ContinuousLinearMap.adjoint U) ∘L U =
      -((U - (1 : E →L[ℝ] E)) + ContinuousLinearMap.adjoint (U - (1 : E →L[ℝ] E)) +
        ContinuousLinearMap.adjoint (U - (1 : E →L[ℝ] E)) ∘L (U - (1 : E →L[ℝ] E))) := by
  set V : E →L[ℝ] E := U - (1 : E →L[ℝ] E) with hV
  have hU : U = V + (1 : E →L[ℝ] E) := by rw [hV]; abel
  have hUa : ContinuousLinearMap.adjoint U =
      ContinuousLinearMap.adjoint V + (1 : E →L[ℝ] E) := by
    rw [hU, map_add, ContinuousLinearMap.adjoint_one]
  rw [hUa, hU]
  congr 1
  rw [ContinuousLinearMap.one_def]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  abel

/-- **From the propagator estimates to the Hilbert–Schmidt projection
input.**  If `U^d_{t,s}` is uniformly bounded in operator norm and
`U^d_{t,s} - 1` is Hilbert–Schmidt with norm `O(√ℓ_N)`, then
`P^d_{s,t} = 1 - (U^d_{t,s})^* U^d_{t,s}` is Hilbert–Schmidt with norm
`O(√ℓ_N)`. -/
theorem exactCoulomb_projection_hs_of_propagator
    {σ : ℝ} {f : ℝ → Phase → ℝ}
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    {T : ℝ} (hOp : ExactCoulombPropagatorOpBound (f := f) Ud T)
    (hHS : ExactCoulombPropagatorHSBound (f := f) Ud σ T) :
    ExactCoulombProjectionHSBound (σ := σ) (f := f) P Ud T := by
  obtain ⟨M, hM0, hMb⟩ := hOp
  obtain ⟨Cu, hCu0, hUHS⟩ := hHS
  refine ⟨(3 + M) * Cu, mul_nonneg (by linarith) hCu0, ?_⟩
  filter_upwards [hUHS, hMb] with N hNHS hMN
  intro s hs t ht
  set U : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := Ud N t s with hUdef
  set V : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := U - 1 with hVdef
  obtain ⟨hV, hVnorm⟩ := hNHS s hs t ht
  have hVnorm' : hsNorm V hV ≤ Cu * Real.sqrt (softLogScale σ N) := hVnorm
  have hVadj : IsHilbertSchmidt (ContinuousLinearMap.adjoint V) :=
    hl_isHilbertSchmidt_adjoint hV
  have hVadjnorm : hsNorm (ContinuousLinearMap.adjoint V) hVadj = hsNorm V hV :=
    m14_hsNorm_adjoint_eq hV
  have hVop : ‖V‖ ≤ M + 1 := by
    calc ‖V‖ = ‖U - 1‖ := rfl
      _ ≤ ‖U‖ + ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ :=
          norm_sub_le _ _
      _ ≤ M + 1 := by
          have h1le : ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
              Lp ℝ 2 (vlasovMeasure f 0))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          linarith [hMN s hs t ht]
  have hVV : IsHilbertSchmidt (ContinuousLinearMap.adjoint V ∘L V) :=
    hl_isHilbertSchmidt_comp_right hVadj V
  have hVadd : IsHilbertSchmidt (V + ContinuousLinearMap.adjoint V) :=
    hl_isHilbertSchmidt_add hV hVadj
  have hW : IsHilbertSchmidt (V + ContinuousLinearMap.adjoint V +
      ContinuousLinearMap.adjoint V ∘L V) :=
    hl_isHilbertSchmidt_add hVadd hVV
  have hPEq : P_R (Ud N) s t =
      -((V + ContinuousLinearMap.adjoint V) +
        ContinuousLinearMap.adjoint V ∘L V) := by
    have h := m14_one_sub_adjoint_mul_eq U
    simpa [P_R, hUdef, hVdef] using h
  have hP : IsHilbertSchmidt (P_R (Ud N) s t) := by
    rw [hPEq]
    exact hl_isHilbertSchmidt_neg hW
  refine ⟨hP, ?_⟩
  obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 (vlasovMeasure f 0))
  rw [← hl_norm_eq_hsNorm e hP]
  have hVj : ‖hlJ e V‖ ≤ Cu * Real.sqrt (softLogScale σ N) := by
    rw [hl_norm_eq_hsNorm e hV]; exact hVnorm'
  have hVadjj : ‖hlJ e (ContinuousLinearMap.adjoint V)‖ = ‖hlJ e V‖ := by
    have h2 : ‖hlJ e (ContinuousLinearMap.adjoint V)‖ ^ 2 = ‖hlJ e V‖ ^ 2 :=
      hl_norm_sq_adjoint hV e
    calc ‖hlJ e (ContinuousLinearMap.adjoint V)‖
        = Real.sqrt (‖hlJ e (ContinuousLinearMap.adjoint V)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖hlJ e V‖ ^ 2) := by rw [h2]
      _ = ‖hlJ e V‖ := Real.sqrt_sq (norm_nonneg _)
  have hVVj : ‖hlJ e (ContinuousLinearMap.adjoint V ∘L V)‖ ≤
      (Cu * Real.sqrt (softLogScale σ N)) * (M + 1) := by
    calc ‖hlJ e (ContinuousLinearMap.adjoint V ∘L V)‖
        ≤ ‖hlJ e (ContinuousLinearMap.adjoint V)‖ * ‖V‖ :=
          hl_norm_comp_right hVadj V e
      _ ≤ (Cu * Real.sqrt (softLogScale σ N)) * (M + 1) := by
          rw [hVadjj]
          exact mul_le_mul hVj hVop (norm_nonneg _)
            (mul_nonneg hCu0 (Real.sqrt_nonneg _))
  have hWj : ‖hlJ e (V + ContinuousLinearMap.adjoint V +
      ContinuousLinearMap.adjoint V ∘L V)‖ ≤
      (3 + M) * Cu * Real.sqrt (softLogScale σ N) := by
    rw [hl_add hVadd hVV e, hl_add hV hVadj e]
    have h1 : ‖hlJ e V + hlJ e (ContinuousLinearMap.adjoint V)‖ ≤
        2 * (Cu * Real.sqrt (softLogScale σ N)) := by
      calc ‖hlJ e V + hlJ e (ContinuousLinearMap.adjoint V)‖
          ≤ ‖hlJ e V‖ + ‖hlJ e (ContinuousLinearMap.adjoint V)‖ := norm_add_le _ _
        _ ≤ Cu * Real.sqrt (softLogScale σ N) + Cu * Real.sqrt (softLogScale σ N) := by
            rw [hVadjj]; exact add_le_add hVj hVj
        _ = 2 * (Cu * Real.sqrt (softLogScale σ N)) := by ring
    calc ‖(hlJ e V + hlJ e (ContinuousLinearMap.adjoint V)) +
          hlJ e (ContinuousLinearMap.adjoint V ∘L V)‖
        ≤ ‖hlJ e V + hlJ e (ContinuousLinearMap.adjoint V)‖ +
            ‖hlJ e (ContinuousLinearMap.adjoint V ∘L V)‖ := norm_add_le _ _
      _ ≤ 2 * (Cu * Real.sqrt (softLogScale σ N)) +
            (Cu * Real.sqrt (softLogScale σ N)) * (M + 1) := add_le_add h1 hVVj
      _ = (3 + M) * Cu * Real.sqrt (softLogScale σ N) := by ring
  rw [hPEq, hl_neg hW e, norm_neg]
  exact hWj

end PropagatorInput

section FinalPropagatorReduction

/-- **Projection bound from the two propagator inputs.**  Combining
`exactCoulomb_projection_hs_of_propagator` and
`exactCoulomb_projection_bound_of_hs`: the frozen projection bound follows
from a uniform operator-norm bound on `U^d_{t,s}` and the Hilbert–Schmidt
estimate `‖U^d_{t,s} - 1‖_HS = O(√ℓ_N)` (the regularised form of `eq:U`),
together with the `Pkernel` representation/bounds from the operator record. -/
theorem exactCoulomb_projection_bound_of_propagator
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P N s t) (P_R (Ud N) s t))
    (hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => P N s t p.1 p.2))
    (hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |P N s t z z'| ≤ CP / softCutoffScale σ N)
    (hUdOp : ExactCoulombPropagatorOpBound (f := f) Ud T)
    (hUdHS : ExactCoulombPropagatorHSBound (f := f) Ud σ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
          (fun z z' =>
            kernelComposition (vlasovMeasure f 0) (P N s t)
                (projectionDifferenceKernel χ f Φ σ N s) z z' +
              kernelComposition (vlasovMeasure f 0)
                (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
                (P N s t) z z'))
          ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) :=
  exactCoulomb_projection_bound_of_hs hTpos hT hσ0 hσ6 hT0 hχ hf hΦ
    P Ud hPrep hPcont hPbdd
    (exactCoulomb_projection_hs_of_propagator P Ud hUdOp hUdHS)

end FinalPropagatorReduction


/-! ## Reduction to the regularised generator shell estimate -/

section ShellReduction

/-- Uniform operator-norm bound on the regularised generator `T^d_N`. -/
def ExactCoulombTdOpBound {f : ℝ → Phase → ℝ}
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (T : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
    ∀ r ∈ Set.Icc (0 : ℝ) T, ‖Td N r‖ ≤ M

/-- **Regularised `eq:U` shell estimate.**  The time integral of the
regularised generator over any subinterval of `[0,T]` is Hilbert–Schmidt
with norm `O(√ℓ_N)`, uniformly in the endpoints.  This is the regularised
Coulomb analogue of the two-time shell estimate (`ShellHSBound`). -/
def ExactCoulombTruncatedShellHSBound {σ : ℝ} {f : ℝ → Phase → ℝ}
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ v ∈ Set.Icc (0 : ℝ) T, u ≤ v →
      ∃ h : IsHilbertSchmidt (∫ r in u..v, Td N r),
        hsNorm (∫ r in u..v, Td N r) h ≤ C * Real.sqrt (softLogScale σ N)

/-- **From the shell estimate to the propagator `U^d - 1` bound.**  On an
interval `[s,t] ⊆ [0,T]`, the Volterra estimate (`HSVolterra`) gives
`‖U^d_{t,s} - 1‖_HS = O(√ℓ_N)`; for `t < s` use the inverse identity
`U_{t,s} - 1 = -U_{t,s}(U_{s,t} - 1)` and the uniform operator-norm bound. -/
theorem exactCoulomb_propagator_hs_of_shell
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hUdProp : ∀ N : ℕ, IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ) (Td N) (Ud N))
    (hTdCont : ∀ᶠ N : ℕ in atTop, ContinuousOn (Td N) (Set.Icc (0 : ℝ) T))
    (hTdOp : ExactCoulombTdOpBound (f := f) Td T)
    (hShell : ExactCoulombTruncatedShellHSBound (σ := σ) (f := f) Td T)
    (hUdOp : ExactCoulombPropagatorOpBound (f := f) Ud T) :
    ExactCoulombPropagatorHSBound (f := f) Ud σ T := by
  obtain ⟨M, hM0, hMb⟩ := hTdOp
  obtain ⟨C, hC0, hShellb⟩ := hShell
  obtain ⟨MU, hMU0, hMUev⟩ := hUdOp
  let Dv : ℝ := Real.sqrt 2 * C * Real.exp (M ^ 2 * T ^ 2)
  have hDv0 : 0 ≤ Dv := by
    unfold Dv
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC0) (Real.exp_pos _).le
  have hDvM0 : 0 ≤ MU * Dv := mul_nonneg hMU0 hDv0
  refine ⟨max Dv (MU * Dv), le_trans hDv0 (le_max_left _ _), ?_⟩
  filter_upwards [hMb, hShellb, hTdCont, hMUev] with N hMN hShellN hContN hMUb
  intro s hs t ht
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  have hℓ0 : 0 ≤ Real.sqrt (softLogScale σ N) := Real.sqrt_nonneg _
  have hUprop := hUdProp N
  -- common integral bound `B = C √ℓ_N`
  have hB0 : 0 ≤ C * Real.sqrt (softLogScale σ N) := mul_nonneg hC0 hℓ0
  have hexp_le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T →
      Real.exp (M ^ 2 * (v - u) ^ 2) ≤ Real.exp (M ^ 2 * T ^ 2) := by
    intro u v hu huv hv
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
    have h1 : 0 ≤ v - u := by linarith
    have h2 : v - u ≤ T := by linarith
    nlinarith [sq_nonneg (v - u), sq_nonneg T]
  rcases le_total s t with hst | hts
  · -- `s ≤ t`: Volterra on `[s,t]` directly
    have hI : Set.Icc s t ⊆ softTimeInterval T0 := fun r hr =>
      ⟨le_trans hs.1 hr.1, le_trans hr.2 (ht.2.trans hT)⟩
    have hcont : ContinuousOn (Td N) (Set.Icc s t) :=
      hContN.mono (fun r hr => ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩)
    have hM : ∀ r ∈ Set.Icc s t, ‖Td N r‖ ≤ M := fun r hr =>
      hMN r ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩
    have hFB : ∀ u ∈ Set.Icc s t,
        ∃ h : IsHilbertSchmidt (∫ r in s..u, Td N r),
          hsNorm (∫ r in s..u, Td N r) h ≤ C * Real.sqrt (softLogScale σ N) := by
      intro u hu
      exact hShellN s hs u ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩ hu.1
    obtain ⟨hHS, hnorm⟩ := hsvolterra_isLinearisedPropagator_sub_one
      (μ := vlasovMeasure f 0) hst hI hUprop hcont hM hB0 hFB
    refine ⟨hHS, ?_⟩
    have hExp := hexp_le s t hs.1 hst ht.2
    have hstep1 : Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) *
          Real.exp (M ^ 2 * (t - s) ^ 2) ≤
        Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) * Real.exp (M ^ 2 * T ^ 2) := by
      apply mul_le_mul_of_nonneg_left hExp
      exact mul_nonneg (Real.sqrt_nonneg 2) hB0
    calc hsNorm (Ud N t s - 1) hHS
        ≤ Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) *
            Real.exp (M ^ 2 * (t - s) ^ 2) := hnorm
      _ ≤ Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) * Real.exp (M ^ 2 * T ^ 2) :=
          hstep1
      _ = Dv * Real.sqrt (softLogScale σ N) := by unfold Dv; ring
      _ ≤ max Dv (MU * Dv) * Real.sqrt (softLogScale σ N) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ0
  · -- `t ≤ s`: Volterra on `[t,s]`, then invert
    have hI : Set.Icc t s ⊆ softTimeInterval T0 := fun r hr =>
      ⟨le_trans ht.1 hr.1, le_trans hr.2 (hs.2.trans hT)⟩
    have hcont : ContinuousOn (Td N) (Set.Icc t s) :=
      hContN.mono (fun r hr => ⟨le_trans ht.1 hr.1, le_trans hr.2 hs.2⟩)
    have hM : ∀ r ∈ Set.Icc t s, ‖Td N r‖ ≤ M := fun r hr =>
      hMN r ⟨le_trans ht.1 hr.1, le_trans hr.2 hs.2⟩
    have hFB : ∀ u ∈ Set.Icc t s,
        ∃ h : IsHilbertSchmidt (∫ r in t..u, Td N r),
          hsNorm (∫ r in t..u, Td N r) h ≤ C * Real.sqrt (softLogScale σ N) := by
      intro u hu
      exact hShellN t ht u ⟨le_trans ht.1 hu.1, le_trans hu.2 hs.2⟩ hu.1
    obtain ⟨hA, hAnorm⟩ := hsvolterra_isLinearisedPropagator_sub_one
      (μ := vlasovMeasure f 0) hts hI hUprop hcont hM hB0 hFB
    -- `A := U s t - 1`; `U t s - 1 = - U t s ∘ A`
    have hUtU : Ud N t s ∘L Ud N s t = 1 := by
      have hc := hUprop.composition t htT0 s hsT0 t htT0
      rwa [hUprop.identity t htT0] at hc
    have halg : Ud N t s - 1 = -(Ud N t s ∘L (Ud N s t - 1)) := by
      have hcomp : Ud N t s ∘L (Ud N s t - 1) = 1 - Ud N t s := by
        rw [ContinuousLinearMap.comp_sub, hUtU]
        have hid : Ud N t s ∘L (1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
            Lp ℝ 2 (vlasovMeasure f 0)) = Ud N t s := by
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
        rw [hid]
      rw [hcomp]
      abel
    have hcompHS : IsHilbertSchmidt (Ud N t s ∘L (Ud N s t - 1)) :=
      hl_isHilbertSchmidt_comp_left (Ud N t s) hA
    have hP : IsHilbertSchmidt (Ud N t s - 1) := by
      rw [halg]
      exact hl_isHilbertSchmidt_neg hcompHS
    refine ⟨hP, ?_⟩
    obtain ⟨ι, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ)
      (E := Lp ℝ 2 (vlasovMeasure f 0))
    rw [← hl_norm_eq_hsNorm e hP]
    have hAnorm' : ‖hlJ e (Ud N s t - 1)‖ ≤ Dv * Real.sqrt (softLogScale σ N) := by
      rw [hl_norm_eq_hsNorm e hA]
      have hExp := hexp_le t s ht.1 hts hs.2
      have hstep1 : Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) *
            Real.exp (M ^ 2 * (s - t) ^ 2) ≤
          Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) * Real.exp (M ^ 2 * T ^ 2) := by
        apply mul_le_mul_of_nonneg_left hExp
        exact mul_nonneg (Real.sqrt_nonneg 2) hB0
      calc hsNorm (Ud N s t - 1) hA
          ≤ Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) *
              Real.exp (M ^ 2 * (s - t) ^ 2) := hAnorm
        _ ≤ Real.sqrt 2 * (C * Real.sqrt (softLogScale σ N)) * Real.exp (M ^ 2 * T ^ 2) :=
            hstep1
        _ = Dv * Real.sqrt (softLogScale σ N) := by unfold Dv; ring
    have hcompnorm : ‖hlJ e (Ud N t s - 1)‖ ≤
        ‖Ud N t s‖ * ‖hlJ e (Ud N s t - 1)‖ := by
      have hneg := hl_neg hcompHS e
      have h1 : ‖hlJ e (Ud N t s - 1)‖ =
          ‖hlJ e (Ud N t s ∘L (Ud N s t - 1))‖ := by
        rw [halg, hl_neg hcompHS e, norm_neg]
      rw [h1]
      exact hl_norm_comp_left (Ud N t s) hA e
    calc ‖hlJ e (Ud N t s - 1)‖
        ≤ ‖Ud N t s‖ * ‖hlJ e (Ud N s t - 1)‖ := hcompnorm
      _ ≤ MU * (Dv * Real.sqrt (softLogScale σ N)) :=
          mul_le_mul (hMUb s hs t ht) hAnorm' (norm_nonneg _) hMU0
      _ ≤ max Dv (MU * Dv) * Real.sqrt (softLogScale σ N) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right ?_ hℓ0
          exact le_max_right _ _

end ShellReduction

section DysonOpBound

/-- **Uniform operator-norm bound on the propagator from the generator.**
If `Ud N` solves the linearised propagator equation for the continuous
generator `Td N` and `Td N` is uniformly bounded in operator norm on
`[0,T]`, then `‖Ud N t s‖` is bounded by a constant independent of `N`. -/
theorem exactCoulomb_propagator_op_bound_of_dyson
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) (hT0 : 0 < T0)
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTdRep : ∀ N : ℕ, ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td N r))
    (hUdProp : ∀ N : ℕ, IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ) (Td N) (Ud N))
    (hTdCont : ∀ᶠ N : ℕ in atTop, ContinuousOn (Td N) (Set.Icc (0 : ℝ) T))
    (hTdOp : ExactCoulombTdOpBound (f := f) Td T) :
    ExactCoulombPropagatorOpBound (f := f) Ud T := by
  obtain ⟨M, hM0, hMb⟩ := hTdOp
  -- the uniform Dyson constant
  let E := Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)
  let K0 : ℝ := ∑' n : ℕ, ‖(1 : E)‖ * ((M * T) ^ n / n.factorial)
  have hsum : Summable (fun n : ℕ => ‖(1 : E)‖ * ((M * T) ^ n / n.factorial)) :=
    (Real.summable_pow_div_factorial (M * T)).mul_left _
  have hK00 : 0 ≤ K0 := tsum_nonneg (fun n => by positivity)
  refine ⟨K0, hK00, ?_⟩
  filter_upwards [hMb, hTdCont] with N hMN hContN
  -- restrict the propagator to `[0,T]`
  set K : ℝ → Phase → Phase → ℝ := fun r =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r with hK
  have hsub : Set.Icc (0 : ℝ) T ⊆ softTimeInterval T0 := fun r hr =>
    ⟨hr.1, hr.2.trans hT⟩
  have hUdT : IsLinearisedPropagator (Set.Icc (0 : ℝ) T) K (Td N) (Ud N) :=
    { identity := fun s hs => (hUdProp N).identity s (hsub hs)
      composition := fun t ht s hs r hr =>
        (hUdProp N).composition t (hsub ht) s (hsub hs) r (hsub hr)
      integral_eq := fun s hs t ht g => (hUdProp N).integral_eq s (hsub hs) t (hsub ht) g
      integrable := fun s hs t ht g => (hUdProp N).integrable s (hsub hs) t (hsub ht) g
      represents := fun t ht => (hUdProp N).represents t (hsub ht) }
  have hrepT : ∀ t ∈ Set.Icc (0 : ℝ) T,
      RepresentsIntegralOperator (K t) (Td N t) := fun t ht => hTdRep N t (hsub ht)
  have hab : (0 : ℝ) ≤ T := hTpos.le
  have hV := rb_isLinearisedPropagator_pr (μ := vlasovMeasure f 0) (K := K) (T := Td N)
    hab hrepT hContN
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T) hUdT hV hContN
  let Tt : ℝ → E := fun r => Td N (Set.projIcc (0 : ℝ) T hab r)
  have hTcont : Continuous Tt :=
    hContN.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc (0 : ℝ) T hab x).2)
  have hTb : ∀ r, ‖Tt r‖ ≤ M := fun r =>
    hMN (Set.projIcc (0 : ℝ) T hab r) (Set.projIcc (0 : ℝ) T hab r).2
  intro s hs t ht
  have heq : Ud N t s = pr_U Tt t s :=
    hid s hs t ht
  rw [heq]
  have hts : |t - s| ≤ T := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  unfold pr_U
  refine tsum_of_norm_bounded hsum.hasSum (fun n => ?_)
  calc ‖pr_dyson Tt s n t‖ ≤ ‖(1 : E)‖ * (M * |t - s|) ^ n / n.factorial :=
        pr_dyson_norm_le hTcont hTb s n t
    _ = ‖(1 : E)‖ * ((M * |t - s|) ^ n / n.factorial) := by ring
    _ ≤ ‖(1 : E)‖ * ((M * T) ^ n / n.factorial) := by
        apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n.factorial)
        apply pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) ?_ n
        exact mul_le_mul_of_nonneg_left hts hM0

end DysonOpBound

section FinalShellReduction

/-- **Projection bound from the regularised shell estimate.**  The frozen
projection bound follows from the regularised `eq:U` two-time shell bound
`ExactCoulombTruncatedShellHSBound`, together with the generator bounds
(continuity and uniform operator norm) and the `Pkernel`/`Ud` record fields. -/
theorem exactCoulomb_projection_bound_of_shell
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P N s t) (P_R (Ud N) s t))
    (hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => P N s t p.1 p.2))
    (hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |P N s t z z'| ≤ CP / softCutoffScale σ N)
    (hTdRep : ∀ N : ℕ, ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td N r))
    (hUdProp : ∀ N : ℕ, IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ) (Td N) (Ud N))
    (hTdCont : ∀ᶠ N : ℕ in atTop, ContinuousOn (Td N) (Set.Icc (0 : ℝ) T))
    (hTdOp : ExactCoulombTdOpBound (f := f) Td T)
    (hShell : ExactCoulombTruncatedShellHSBound (σ := σ) (f := f) Td T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
          (fun z z' =>
            kernelComposition (vlasovMeasure f 0) (P N s t)
                (projectionDifferenceKernel χ f Φ σ N s) z z' +
              kernelComposition (vlasovMeasure f 0)
                (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
                (P N s t) z z'))
          ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  have hUdOp := exactCoulomb_propagator_op_bound_of_dyson hTpos hT hT0 Td Ud
    hTdRep hUdProp hTdCont hTdOp
  have hUdHS := exactCoulomb_propagator_hs_of_shell hTpos hT hσ0 hT0 hχ Td Ud
    hUdProp hTdCont hTdOp hShell hUdOp
  exact exactCoulomb_projection_bound_of_propagator hTpos hT hσ0 hσ6 hT0 hχ hf hΦ
    P Ud hPrep hPcont hPbdd hUdOp hUdHS

end FinalShellReduction

section GeneratorContinuity

lemma m14_regField_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField 2 χ R f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := soft_exists_spatialMajorant hf hT0
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKc := pr_regKernel_continuous hα hχ hR
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ R y‖ ≤ R ^ (-2 : ℝ) :=
    fun y => pr_regKernel_bound hα hχ hR y
  have hρc := soft_spatialDensity_continuousOn hf.regularity
  unfold regularisedRieszField
  refine continuousOn_of_dominated (bound := fun y => W y * R ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((soft_spatialDensity_continuous hf hp.1).smul
      (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hWb p.1 hp.1 y) (hKb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hWb p.1 hp.1 y))
  · exact hWint.mul_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) :=
      hρc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hK : ContinuousOn (fun p : ℝ × Pos => regularisedKernel 2 χ R (p.2 - y))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) :=
      (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hK

lemma m14_flow_time_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ t 0 z) (softTimeInterval T0) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
  have hmap : ContinuousOn (fun t : ℝ => (t, z)) (softTimeInterval T0) :=
    continuousOn_id.prodMk continuousOn_const
  exact hc.comp hmap (fun t ht => ⟨ht, mem_univ _⟩)

lemma m14_regPulled_continuousOn_time {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (z z' : Phase) :
    ContinuousOn (fun t => regularisedPulledBackKernel 2 χ R f Φ t z z')
      (softTimeInterval T0) := by
  have hΦz := m14_flow_time_continuousOn hΦ z
  have hΦz' := m14_flow_time_continuousOn hΦ z'
  have hpz : ContinuousOn (fun t => (Φ t 0 z).1) (softTimeInterval T0) :=
    continuous_fst.comp_continuousOn hΦz
  have hpz' : ContinuousOn (fun t => (Φ t 0 z').1) (softTimeInterval T0) :=
    continuous_fst.comp_continuousOn hΦz'
  have hS : ContinuousOn (fun t => velocityScore f t (Φ t 0 z)) (softTimeInterval T0) :=
    (soft_velocityScore_continuousOn hf hT0).comp
      (continuousOn_id.prodMk hΦz) (fun t ht => ⟨ht, mem_univ _⟩)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK : ContinuousOn (fun t => regularisedKernel 2 χ R ((Φ t 0 z).1 - (Φ t 0 z').1))
      (softTimeInterval T0) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpz.sub hpz')
  have hE : ContinuousOn (fun t => regularisedRieszField 2 χ R f t (Φ t 0 z).1)
      (softTimeInterval T0) :=
    (m14_regField_continuousOn hf hT0 hχ hR).comp (continuousOn_id.prodMk hpz)
      (fun t ht => ⟨ht, mem_univ _⟩)
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
    position
  exact hS.inner (hK.sub hE)

lemma m14_regTR_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) (TR t)) :
    ContinuousOn TR (softTimeInterval T0) := by
  haveI := m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  obtain ⟨M, hM0, hM⟩ := m14_regPulled_bound hf hΦ hT0 hχ hR
  have hM0' : 0 ≤ M * (R ^ (-2 : ℝ) + R ^ (-2 : ℝ)) :=
    mul_nonneg hM0 (add_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hR.le _))
  exact rb_norm_continuousOn_of_kernel hM0' hrep
    (fun t ht => m14_reg_pulled_measurable hf hΦ hT0 hχ hR ht)
    (fun t ht x y => hM t ht x y)
    (fun x y => m14_regPulled_continuousOn_time hf hΦ hT0 hχ hR x y)

end GeneratorContinuity

section UniformL1Bounds

lemma m14_regKernel_norm_le_inv_sq {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ}
    (hR : 0 < R) (y : Pos) :
    ‖regularisedKernel 2 χ R y‖ ≤ ‖y‖ ^ (-2 : ℝ) := by
  by_cases hy : y = 0
  · subst hy
    rw [regularisedKernel_zero]
    simp
  · rw [regularisedKernel_of_pos hR, norm_smul, norm_rieszKernel 2 hy]
    have hχv : χ (‖y‖ / R) ∈ Set.Icc (0 : ℝ) 1 :=
      hχ.mem_Icc (div_nonneg (norm_nonneg _) hR.le)
    have hle : ‖1 - χ (‖y‖ / R)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hχv.1, hχv.2]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hle

lemma m14_ball_shift_integral (x : Pos) :
    ∫ y : Pos in Metric.ball x 1, ‖x - y‖ ^ (-2 : ℝ) = m14CutoffCoreIntegral := by
  have hind : ∫ y : Pos in Metric.ball x 1, ‖x - y‖ ^ (-2 : ℝ) =
      ∫ y : Pos, (Metric.ball x 1).indicator (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ)) y := by
    rw [integral_indicator measurableSet_ball]
  have hshift : (fun y : Pos => (Metric.ball x 1).indicator
        (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ)) y) =
      fun y : Pos => (Metric.ball (0 : Pos) 1).indicator
        (fun z : Pos => ‖z‖ ^ (-2 : ℝ)) (x - y) := by
    funext y
    by_cases hy : y ∈ Metric.ball x 1
    · have hy' : x - y ∈ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      simp [Set.indicator, hy, hy']
    · have hy' : x - y ∉ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      simp [Set.indicator, hy, hy']
  rw [hind, hshift, integral_sub_left_eq_self
    (fun z : Pos => (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => ‖z‖ ^ (-2 : ℝ)) z)
    volume x]
  exact integral_indicator (μ := (volume : Measure Pos)) (s := Metric.ball (0 : Pos) 1)
    (f := fun z : Pos => ‖z‖ ^ (-2 : ℝ)) measurableSet_ball

lemma m14_ball_shift_integrable (x : Pos) :
    IntegrableOn (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ)) (Metric.ball x 1) volume := by
  have hmp : MeasurePreserving (fun y : Pos => x - y) (volume : Measure Pos) volume :=
    Measure.measurePreserving_sub_left volume x
  have hcore : Integrable ((Metric.ball (0 : Pos) 1).indicator
      (fun z : Pos => ‖z‖ ^ (-2 : ℝ))) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact m14_cutoffCoreIntegrable
  have hcomp : Integrable (((Metric.ball (0 : Pos) 1).indicator
      (fun z : Pos => ‖z‖ ^ (-2 : ℝ))) ∘ (fun y : Pos => x - y)) volume :=
    hmp.integrable_comp_of_integrable hcore
  have heq : (((Metric.ball (0 : Pos) 1).indicator (fun z : Pos => ‖z‖ ^ (-2 : ℝ))) ∘
        (fun y : Pos => x - y)) =
      (Metric.ball x 1).indicator (fun y : Pos => ‖x - y‖ ^ (-2 : ℝ)) := by
    funext y
    by_cases hy : y ∈ Metric.ball x 1
    · have hy' : x - y ∈ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      simp [Set.indicator, hy, hy']
    · have hy' : x - y ∉ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      simp [Set.indicator, hy, hy']
  rw [heq] at hcomp
  exact (integrable_indicator_iff measurableSet_ball).mp hcomp

lemma m14_spatialDensity_mul_regKernel_integral_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {Cρ0 : ℝ} (hCρ00 : 0 ≤ Cρ0)
    (hCρ : ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ0 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    ∫ y : Pos, spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ ≤
      Cρ0 * m14CutoffCoreIntegral + 1 := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hρI := m14_spatialDensity_integrable hf hs
  have hρnn : ∀ y : Pos, 0 ≤ spatialDensity f s y := m14_spatialDensity_nonneg hf hs
  have hρbdd : ∀ y : Pos, spatialDensity f s y ≤ Cρ0 := by
    intro y
    have h := m14_spatialDensity_bound_apply hf hCρ00 hCρ hs y
    rwa [abs_of_nonneg (hρnn y)] at h
  have hKbdd : ∀ y : Pos, ‖regularisedKernel 2 χ R (x - y)‖ ≤ R ^ (-2 : ℝ) :=
    fun y => pr_regKernel_bound hα hχ hR _
  have hmeas_int : AEStronglyMeasurable (fun y : Pos => spatialDensity f s y *
      ‖regularisedKernel 2 χ R (x - y)‖) volume := by
    have hρc : Continuous (fun y : Pos => spatialDensity f s y) :=
      soft_spatialDensity_continuous hf hs
    have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
    have hc : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
    exact (hρc.measurable.mul ((hKm.comp hc).norm)).aestronglyMeasurable
  have hInt : Integrable (fun y : Pos => spatialDensity f s y *
      ‖regularisedKernel 2 χ R (x - y)‖) volume := by
    refine (hρI.const_mul (R ^ (-2 : ℝ))).mono' hmeas_int (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρnn y) (norm_nonneg _))]
    have h1 : spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ ≤
        spatialDensity f s y * R ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left (hKbdd y) (hρnn y)
    have h2 : spatialDensity f s y * R ^ (-2 : ℝ) = R ^ (-2 : ℝ) * spatialDensity f s y :=
      mul_comm _ _
    linarith
  have hsplit : ∫ y : Pos, spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ =
      (∫ y : Pos in Metric.ball x 1, spatialDensity f s y *
          ‖regularisedKernel 2 χ R (x - y)‖) +
        (∫ y : Pos in (Metric.ball x 1)ᶜ, spatialDensity f s y *
          ‖regularisedKernel 2 χ R (x - y)‖) :=
    (integral_add_compl (μ := (volume : Measure Pos)) (s := Metric.ball x 1)
      (f := fun y : Pos => spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖)
      measurableSet_ball hInt).symm
  have hBallInt : IntegrableOn (fun y : Pos => Cρ0 * ‖x - y‖ ^ (-2 : ℝ))
      (Metric.ball x 1) volume :=
    (m14_ball_shift_integrable x).const_mul Cρ0
  have hBall_le : ∫ y : Pos in Metric.ball x 1, spatialDensity f s y *
        ‖regularisedKernel 2 χ R (x - y)‖ ≤
      ∫ y : Pos in Metric.ball x 1, Cρ0 * ‖x - y‖ ^ (-2 : ℝ) := by
    have hpoint : ∀ y : Pos, spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ ≤
        Cρ0 * ‖x - y‖ ^ (-2 : ℝ) := by
      intro y
      exact mul_le_mul (hρbdd y) (m14_regKernel_norm_le_inv_sq hχ hR (x - y))
        (norm_nonneg _) hCρ00
    exact setIntegral_mono_on hInt.integrableOn hBallInt measurableSet_ball
      (fun y _ => hpoint y)
  have hBall_eq : ∫ y : Pos in Metric.ball x 1, Cρ0 * ‖x - y‖ ^ (-2 : ℝ) =
      Cρ0 * m14CutoffCoreIntegral := by
    rw [integral_const_mul, m14_ball_shift_integral x]
  have hCompl_le : ∫ y : Pos in (Metric.ball x 1)ᶜ, spatialDensity f s y *
        ‖regularisedKernel 2 χ R (x - y)‖ ≤
      ∫ y : Pos in (Metric.ball x 1)ᶜ, spatialDensity f s y := by
    have hpoint : ∀ y : Pos, y ∈ (Metric.ball x 1)ᶜ →
        spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ ≤ spatialDensity f s y := by
      intro y hy
      have hy1 : 1 ≤ ‖x - y‖ := by
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt,
          norm_sub_rev] at hy
        exact hy
      have hKle : ‖regularisedKernel 2 χ R (x - y)‖ ≤ 1 :=
        (m14_regKernel_norm_le_inv_sq hχ hR (x - y)).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hKle (hρnn y)
      simpa using hmul
    exact setIntegral_mono_on hInt.integrableOn hρI.integrableOn
      measurableSet_ball.compl hpoint
  have hcomp := integral_add_compl (μ := (volume : Measure Pos))
      (s := Metric.ball x 1) (f := fun y : Pos => spatialDensity f s y)
      measurableSet_ball hρI
  have hρmass := m14_spatialDensity_integral hf hΦ hT0 hs
  have hBall_nonneg : 0 ≤ ∫ y : Pos in Metric.ball x 1, spatialDensity f s y :=
    integral_nonneg fun y => hρnn y
  have hCompl_le_one : ∫ y : Pos in (Metric.ball x 1)ᶜ, spatialDensity f s y ≤ 1 := by
    linarith
  have hmain : ∫ y : Pos, spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ ≤
      Cρ0 * m14CutoffCoreIntegral + 1 := by
    rw [hsplit, ← hBall_eq]
    linarith [hBall_le, hCompl_le, hCompl_le_one]
  exact hmain

lemma m14_regField_bound_unif {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {Cρ0 : ℝ} (hCρ00 : 0 ≤ Cρ0)
    (hCρ : ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ0 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    ‖regularisedRieszField 2 χ R f s x‖ ≤ Cρ0 * m14CutoffCoreIntegral + 1 := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hρI := m14_spatialDensity_integrable hf hs
  have hρnn : ∀ y : Pos, 0 ≤ spatialDensity f s y := m14_spatialDensity_nonneg hf hs
  have hInt : Integrable (fun y : Pos => spatialDensity f s y *
      ‖regularisedKernel 2 χ R (x - y)‖) volume := by
    have hmeas : AEStronglyMeasurable (fun y : Pos => spatialDensity f s y *
        ‖regularisedKernel 2 χ R (x - y)‖) volume := by
      have hρc : Continuous (fun y : Pos => spatialDensity f s y) :=
        soft_spatialDensity_continuous hf hs
      have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
      have hc : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
      exact (hρc.measurable.mul ((hKm.comp hc).norm)).aestronglyMeasurable
    refine (hρI.const_mul (R ^ (-2 : ℝ))).mono' hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρnn y) (norm_nonneg _))]
    calc spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖
        ≤ spatialDensity f s y * R ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hR _) (hρnn y)
      _ = R ^ (-2 : ℝ) * spatialDensity f s y := mul_comm _ _
  unfold regularisedRieszField
  calc ‖∫ y : Pos, spatialDensity f s y • regularisedKernel 2 χ R (x - y)‖
      ≤ ∫ y : Pos, ‖spatialDensity f s y • regularisedKernel 2 χ R (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : Pos, spatialDensity f s y * ‖regularisedKernel 2 χ R (x - y)‖ := by
        congr 1; funext y
        rw [norm_smul, Real.norm_of_nonneg (hρnn y)]
    _ ≤ Cρ0 * m14CutoffCoreIntegral + 1 :=
        m14_spatialDensity_mul_regKernel_integral_le hf hΦ hT0 hCρ00 hCρ hχ hR hs x

end UniformL1Bounds

section UniformGeneratorL1

lemma m14_regLinearised_norm_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} {s : ℝ} {B : ℝ}
    (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B) (w w' : Phase) :
    ‖regularisedLinearisedKernel 2 χ R f s w w'‖ ≤
      B * (‖regularisedKernel 2 χ R (position w - position w')‖ +
        ‖regularisedRieszField 2 χ R f s (position w)‖) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB w)
  unfold regularisedLinearisedKernel regularisedForceKernel
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hB w) (norm_sub_le _ _) (norm_nonneg _) hB0

lemma m14_regKernel_norm_sub_comm {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (a b : Pos) :
    ‖regularisedKernel 2 χ R (a - b)‖ = ‖regularisedKernel 2 χ R (b - a)‖ := by
  have h : b - a = -(a - b) := by abel
  rw [h, m14_regularisedKernel_neg hR, norm_neg]

/-- Uniform `L¹` row bound for the regularised pulled-back kernel:
`∫⁻ z', |K^R_s(z,z')| dμ₀(z') ≤ C`, with `C` independent of `R > 0`, `s`, `z`. -/
theorem m14_regKernel_row_lintegral_bound {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
      ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ
          ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB0, hB⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ0, hCρ00, hCρ⟩ := soft_spatialDensity_bound hf.regularity
  refine ⟨B * (2 * Cρ0 * m14CutoffCoreIntegral + 2), ?_, ?_⟩
  · exact mul_nonneg hB0 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCρ00)
      m14CutoffCoreIntegral_nonneg) (by norm_num))
  intro R hR s hs z
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) := by
    rw [← (hΦ.pushes_measure s hs).map_eq]; infer_instance
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  -- change of variables `z' = Φ 0 s z'₁`
  have hgm : Measurable (fun z' : Phase =>
      ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ) :=
    ((m14_reg_pulled_measurable hf hΦ hT0 hχ hR hs).comp
      (measurable_const.prodMk measurable_id)).enorm
  have hmap := hΦ.pushes_measure_backward s hs
  have hchange : ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ
        ∂(vlasovMeasure f 0) =
      ∫⁻ z' : Phase, ‖regularisedPulledBackKernel 2 χ R f Φ s z (Φ 0 s z')‖ₑ
        ∂(vlasovMeasure f s) := by
    rw [← hmap.map_eq]
    exact lintegral_map
      (f := fun z' => ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ)
      (g := Φ 0 s) hgm hmap.measurable
  rw [hchange]
  have hgm2 : Measurable (fun z' : Phase =>
      ‖regularisedPulledBackKernel 2 χ R f Φ s z (Φ 0 s z')‖ₑ) :=
    hgm.comp hmap.measurable
  rw [vlasovMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (m14_density_measurable hf hs) hgm2]
  -- physical variables at time `s`
  set z₁ : Phase := Φ s 0 z with hz₁
  have hQcomp : ∀ z' : Phase,
      regularisedPulledBackKernel 2 χ R f Φ s z (Φ 0 s z') =
        regularisedLinearisedKernel 2 χ R f s z₁ z' := by
    intro z'
    have hcomp : Φ s 0 (Φ 0 s z') = z' := by
      have h1 := hΦ.composition s hs 0 h0 s hs z'
      rw [h1, hΦ.identity s hs z']
    dsimp only [regularisedPulledBackKernel, hz₁]
    rw [hcomp]
  have hpoint : ∀ z' : Phase,
      ‖regularisedLinearisedKernel 2 χ R f s z₁ z'‖ ≤
        B * (‖regularisedKernel 2 χ R (position z₁ - position z')‖ +
          ‖regularisedRieszField 2 χ R f s (position z₁)‖) :=
    fun z' => m14_regLinearised_norm_le (T0 := T0) (hB s hs) z₁ z'
  let H : Phase → ℝ := fun z' => f s z' *
    (B * (‖regularisedKernel 2 χ R (position z₁ - position z')‖ +
      ‖regularisedRieszField 2 χ R f s (position z₁)‖))
  have hlin_le : ∫⁻ z' : Phase, (ENNReal.ofReal (f s z') *
        ‖regularisedPulledBackKernel 2 χ R f Φ s z (Φ 0 s z')‖ₑ) ∂volume
      ≤ ∫⁻ z' : Phase, ENNReal.ofReal (H z') ∂volume := by
    refine lintegral_mono fun z' => ?_
    rw [hQcomp z', ← ofReal_norm]
    have hfz0 : 0 ≤ f s z' := (SoftProfileCoulomb.positive_at hf hs z').le
    rw [← ENNReal.ofReal_mul hfz0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpoint z') hfz0)
  -- integrability of the majorant
  have hEp : ‖regularisedRieszField 2 χ R f s (position z₁)‖ ≤ Cρ0 * m14CutoffCoreIntegral + 1 :=
    m14_regField_bound_unif hf hΦ hT0 hCρ00 hCρ hχ hR hs (position z₁)
  have hH_int : Integrable H volume := by
    have hmeasH : AEStronglyMeasurable H volume := by
      have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
      have hcont : Continuous (fun z' : Phase => position z₁ - position z') :=
        continuous_const.sub continuous_fst
      have h1 : Measurable (fun z' : Phase => f s z') :=
        (hf.regularity.slice_contDiff s hs).continuous.measurable
      have h2 : Measurable (fun z' : Phase =>
          B * (‖regularisedKernel 2 χ R (position z₁ - position z')‖ +
            ‖regularisedRieszField 2 χ R f s (position z₁)‖)) :=
        measurable_const.mul (((hKm.comp hcont.measurable).norm).add measurable_const)
      exact (h1.mul h2).aestronglyMeasurable
    have hbdd : ∀ z' : Phase, ‖B * (‖regularisedKernel 2 χ R (position z₁ - position z')‖ +
          ‖regularisedRieszField 2 χ R f s (position z₁)‖)‖ ≤
        B * (R ^ (-2 : ℝ) + (Cρ0 * m14CutoffCoreIntegral + 1)) := by
      intro z'
      have h1 : 0 ≤ ‖regularisedKernel 2 χ R (position z₁ - position z')‖ := norm_nonneg _
      have h2 : 0 ≤ ‖regularisedRieszField 2 χ R f s (position z₁)‖ := norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB0 (add_nonneg h1 h2))]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _) hEp) hB0
    have hb := (hf.classical.integrable s hs).bdd_mul
      (f := fun z' : Phase => B * (‖regularisedKernel 2 χ R (position z₁ - position z')‖ +
          ‖regularisedRieszField 2 χ R f s (position z₁)‖))
      (by
        have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
        have hcont : Continuous (fun z' : Phase => position z₁ - position z') :=
          continuous_const.sub continuous_fst
        exact (measurable_const.mul (((hKm.comp hcont.measurable).norm).add
          measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun z' => hbdd z')
    refine hb.congr (Eventually.of_forall fun z' => ?_)
    simp only [H]; ring
  have hH_nn : ∀ z' : Phase, 0 ≤ H z' := by
    intro z'
    exact mul_nonneg (SoftProfileCoulomb.positive_at hf hs z').le
      (mul_nonneg hB0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  -- evaluate the real integral
  let aK : Phase → ℝ := fun z' => ‖regularisedKernel 2 χ R (position z₁ - position z')‖
  have hH_split : ∫ z' : Phase, H z' ∂volume =
      B * (∫ z' : Phase, f s z' * aK z' ∂volume) +
        B * ‖regularisedRieszField 2 χ R f s (position z₁)‖ := by
    have h1 : H = fun z' => B * (f s z' * aK z') +
        (B * ‖regularisedRieszField 2 χ R f s (position z₁)‖) * f s z' := by
      funext z'; simp only [H, aK]; ring
    have hInt1 : Integrable (fun z' : Phase => B * (f s z' * aK z')) volume := by
      have hb : ∀ z' : Phase, aK z' ≤ R ^ (-2 : ℝ) :=
        fun z' => pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _
      have hmeas_a : AEStronglyMeasurable aK volume := by
        have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
        have hcont : Continuous (fun z' : Phase => position z₁ - position z') :=
          continuous_const.sub continuous_fst
        exact ((hKm.comp hcont.measurable).norm).aestronglyMeasurable
      have hbdd := (hf.classical.integrable s hs).bdd_mul (f := aK) hmeas_a
        (Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hb z')
      refine (hbdd.const_mul B).congr (Eventually.of_forall fun z' => ?_)
      ring
    have hInt2 : Integrable (fun z' : Phase =>
        (B * ‖regularisedRieszField 2 χ R f s (position z₁)‖) * f s z') volume :=
      (hf.classical.integrable s hs).const_mul _
    rw [h1, integral_add hInt1 hInt2]
    have hmass : ∫ a : Phase, f s a = 1 := m14_vlasov_mass_one hf hΦ hT0 hs
    have hc : ∫ a : Phase, (B * ‖regularisedRieszField 2 χ R f s (position z₁)‖) * f s a =
        B * ‖regularisedRieszField 2 χ R f s (position z₁)‖ := by
      rw [integral_const_mul, hmass, mul_one]
    have hc2 : ∫ a : Phase, B * (f s a * aK a) =
        B * ∫ z' : Phase, f s z' * aK z' := by
      rw [integral_const_mul]
    rw [hc, hc2]
  have hFirst : ∫ z' : Phase, f s z' * aK z' ∂volume ≤ Cρ0 * m14CutoffCoreIntegral + 1 := by
    let gpos : Pos → ℝ := fun x' =>
      ‖regularisedKernel 2 χ R (position z₁ - x')‖
    have haK_eq : aK = fun z' : Phase => gpos z'.1 := by
      funext z'; simp [aK, gpos, position]
    have hbdd : ∀ x' : Pos, ‖gpos x'‖ ≤ R ^ (-2 : ℝ) := by
      intro x'
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _
    have hmeas_g : AEStronglyMeasurable (fun z' : Phase => gpos z'.1) volume := by
      rw [← haK_eq]
      have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
      have hcont : Continuous (fun z' : Phase => position z₁ - position z') :=
        continuous_const.sub continuous_fst
      exact ((hKm.comp hcont.measurable).norm).aestronglyMeasurable
    have hIntF : Integrable (fun z' : Phase => f s z' * gpos z'.1) volume := by
      have hb := (hf.classical.integrable s hs).bdd_mul (f := fun z' : Phase => gpos z'.1)
        hmeas_g (Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          simpa [gpos] using hbdd z'.1)
      refine hb.congr (Eventually.of_forall fun z' => ?_)
      ring
    have hfub := m14_integral_phase_fst_factor hf hs hIntF
    calc ∫ z' : Phase, f s z' * aK z'
        = ∫ z' : Phase, f s z' * gpos z'.1 := by rw [haK_eq]
      _ = ∫ x' : Pos, spatialDensity f s x' * gpos x' := hfub
      _ ≤ Cρ0 * m14CutoffCoreIntegral + 1 :=
          m14_spatialDensity_mul_regKernel_integral_le hf hΦ hT0 hCρ00 hCρ hχ hR hs
            (position z₁)
  have hRE : ‖regularisedRieszField 2 χ R f s (position z₁)‖ ≤
      Cρ0 * m14CutoffCoreIntegral + 1 := hEp
  have hH_eq : ∫⁻ z' : Phase, ENNReal.ofReal (H z') ∂volume =
      ENNReal.ofReal (∫ z' : Phase, H z' ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hH_int (Eventually.of_forall hH_nn)).symm
  have hreal : ∫ z' : Phase, H z' ∂volume ≤
      B * (2 * Cρ0 * m14CutoffCoreIntegral + 2) := by
    rw [hH_split]
    have h1 := mul_le_mul_of_nonneg_left hFirst hB0
    have h2 := mul_le_mul_of_nonneg_left hRE hB0
    nlinarith [h1, h2]
  calc ∫⁻ z' : Phase, (ENNReal.ofReal (f s z') *
        ‖regularisedPulledBackKernel 2 χ R f Φ s z (Φ 0 s z')‖ₑ) ∂volume
      ≤ ∫⁻ z' : Phase, ENNReal.ofReal (H z') ∂volume := hlin_le
    _ = ENNReal.ofReal (∫ z' : Phase, H z' ∂volume) := hH_eq
    _ ≤ ENNReal.ofReal (B * (2 * Cρ0 * m14CutoffCoreIntegral + 2)) :=
        ENNReal.ofReal_le_ofReal hreal

end UniformGeneratorL1

section UniformGeneratorL1Col

/-- Uniform `L¹` column bound for the regularised pulled-back kernel:
`∫⁻ z, |K^R_s(z,z')| dμ₀(z) ≤ C`, with `C` independent of `R > 0`, `s`, `z'`. -/
theorem m14_regKernel_column_lintegral_bound {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ softTimeInterval T0, ∀ z' : Phase,
      ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ
          ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB0, hB⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ0, hCρ00, hCρ⟩ := soft_spatialDensity_bound hf.regularity
  refine ⟨B * (2 * Cρ0 * m14CutoffCoreIntegral + 2), ?_, ?_⟩
  · exact mul_nonneg hB0 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCρ00)
      m14CutoffCoreIntegral_nonneg) (by norm_num))
  intro R hR s hs z'
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) := by
    rw [← (hΦ.pushes_measure s hs).map_eq]; infer_instance
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hgm : Measurable (fun z : Phase =>
      ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ) :=
    ((m14_reg_pulled_measurable hf hΦ hT0 hχ hR hs).comp
      (measurable_id.prodMk measurable_const)).enorm
  have hmap := hΦ.pushes_measure_backward s hs
  have hchange : ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ
        ∂(vlasovMeasure f 0) =
      ∫⁻ z₁ : Phase, ‖regularisedPulledBackKernel 2 χ R f Φ s (Φ 0 s z₁) z'‖ₑ
        ∂(vlasovMeasure f s) := by
    rw [← hmap.map_eq]
    exact lintegral_map
      (f := fun z => ‖regularisedPulledBackKernel 2 χ R f Φ s z z'‖ₑ)
      (g := Φ 0 s) hgm hmap.measurable
  rw [hchange]
  have hgm2 : Measurable (fun z₁ : Phase =>
      ‖regularisedPulledBackKernel 2 χ R f Φ s (Φ 0 s z₁) z'‖ₑ) :=
    hgm.comp hmap.measurable
  rw [vlasovMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (m14_density_measurable hf hs) hgm2]
  set z₁' : Phase := Φ s 0 z' with hz₁'
  have hQcomp : ∀ z₁ : Phase,
      regularisedPulledBackKernel 2 χ R f Φ s (Φ 0 s z₁) z' =
        regularisedLinearisedKernel 2 χ R f s z₁ z₁' := by
    intro z₁
    have hcomp : Φ s 0 (Φ 0 s z₁) = z₁ := by
      have h1 := hΦ.composition s hs 0 h0 s hs z₁
      rw [h1, hΦ.identity s hs z₁]
    dsimp only [regularisedPulledBackKernel, hz₁']
    rw [hcomp]
  let Efun : Phase → ℝ := fun z₁ => ‖regularisedRieszField 2 χ R f s (position z₁)‖
  let aK : Phase → ℝ := fun z₁ => ‖regularisedKernel 2 χ R (position z₁ - position z₁')‖
  have hpoint : ∀ z₁ : Phase,
      ‖regularisedLinearisedKernel 2 χ R f s z₁ z₁'‖ ≤ B * (aK z₁ + Efun z₁) := by
    intro z₁
    have h := m14_regLinearised_norm_le (T0 := T0) (χ := χ) (R := R) (hB s hs) z₁ z₁'
    simpa [aK, Efun] using h
  let H : Phase → ℝ := fun z₁ => f s z₁ * (B * (aK z₁ + Efun z₁))
  have hlin_le : ∫⁻ z₁ : Phase, (ENNReal.ofReal (f s z₁) *
        ‖regularisedPulledBackKernel 2 χ R f Φ s (Φ 0 s z₁) z'‖ₑ) ∂volume
      ≤ ∫⁻ z₁ : Phase, ENNReal.ofReal (H z₁) ∂volume := by
    refine lintegral_mono fun z₁ => ?_
    rw [hQcomp z₁, ← ofReal_norm]
    have hfz0 : 0 ≤ f s z₁ := (SoftProfileCoulomb.positive_at hf hs z₁).le
    rw [← ENNReal.ofReal_mul hfz0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpoint z₁) hfz0)
  have hEp : ∀ z₁ : Phase, Efun z₁ ≤ Cρ0 * m14CutoffCoreIntegral + 1 := by
    intro z₁
    exact m14_regField_bound_unif hf hΦ hT0 hCρ00 hCρ hχ hR hs (position z₁)
  have h1a : AEStronglyMeasurable (fun z₁ : Phase => aK z₁) volume := by
    have hKm : Measurable (regularisedKernel 2 χ R) := pr_regKernel_measurable hχ hR
    have hcont : Continuous (fun z₁ : Phase => position z₁ - position z₁') :=
      continuous_fst.sub continuous_const
    exact ((hKm.comp hcont.measurable).norm).aestronglyMeasurable
  have h2a : AEStronglyMeasurable (fun z₁ : Phase => Efun z₁) volume := by
    have hEm : Measurable (fun x : Pos => regularisedRieszField 2 χ R f s x) :=
      m14_regField_measurable hf hs hχ hR
    exact ((hEm.comp measurable_fst).norm).aestronglyMeasurable
  have hH_int : Integrable H volume := by
    have hmeasH : AEStronglyMeasurable H volume := by
      have hf1 : Measurable (fun z₁ : Phase => f s z₁) :=
        (hf.regularity.slice_contDiff s hs).continuous.measurable
      exact (hf1.aestronglyMeasurable.mul (measurable_const.aestronglyMeasurable.mul (h1a.add h2a)))
    have hbdd : ∀ z₁ : Phase, ‖B * (aK z₁ + Efun z₁)‖ ≤
        B * (R ^ (-2 : ℝ) + (Cρ0 * m14CutoffCoreIntegral + 1)) := by
      intro z₁
      have h1n : 0 ≤ aK z₁ := norm_nonneg _
      have h2n : 0 ≤ Efun z₁ := norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB0 (add_nonneg h1n h2n))]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hEp z₁)) hB0
      exact pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _
    have hb := (hf.classical.integrable s hs).bdd_mul
      (f := fun z₁ : Phase => B * (aK z₁ + Efun z₁))
      (by exact (measurable_const.aestronglyMeasurable.mul (h1a.add h2a)))
      (Eventually.of_forall fun z₁ => hbdd z₁)
    refine hb.congr (Eventually.of_forall fun z₁ => ?_)
    simp only [H]; ring
  have hH_nn : ∀ z₁ : Phase, 0 ≤ H z₁ := by
    intro z₁
    exact mul_nonneg (SoftProfileCoulomb.positive_at hf hs z₁).le
      (mul_nonneg hB0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hH_split : ∫ z₁ : Phase, H z₁ ∂volume =
      B * (∫ z₁ : Phase, f s z₁ * aK z₁ ∂volume) +
        B * (∫ z₁ : Phase, f s z₁ * Efun z₁ ∂volume) := by
    have h1 : H = fun z₁ => B * (f s z₁ * aK z₁) + B * (f s z₁ * Efun z₁) := by
      funext z₁; simp only [H]; ring
    have hInt1 : Integrable (fun z₁ : Phase => B * (f s z₁ * aK z₁)) volume := by
      have hb : ∀ z₁ : Phase, aK z₁ ≤ R ^ (-2 : ℝ) :=
        fun z₁ => pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _
      have hbdd := (hf.classical.integrable s hs).bdd_mul (f := aK) h1a
        (Eventually.of_forall fun z₁ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hb z₁)
      refine (hbdd.const_mul B).congr (Eventually.of_forall fun z₁ => ?_)
      ring
    have hInt2 : Integrable (fun z₁ : Phase => B * (f s z₁ * Efun z₁)) volume := by
      have hbddE : ∀ z₁ : Phase, ‖Efun z₁‖ ≤ Cρ0 * m14CutoffCoreIntegral + 1 := by
        intro z₁
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hEp z₁
      have hb := (hf.classical.integrable s hs).bdd_mul (f := Efun) h2a
        (Eventually.of_forall fun z₁ => hbddE z₁)
      refine (hb.const_mul B).congr (Eventually.of_forall fun z₁ => ?_)
      ring
    rw [h1, integral_add hInt1 hInt2]
    have hc1 : ∫ z₁ : Phase, B * (f s z₁ * aK z₁) =
        B * ∫ z₁ : Phase, f s z₁ * aK z₁ := by rw [integral_const_mul]
    have hc2 : ∫ z₁ : Phase, B * (f s z₁ * Efun z₁) =
        B * ∫ z₁ : Phase, f s z₁ * Efun z₁ := by rw [integral_const_mul]
    rw [hc1, hc2]
  have hFirst : ∫ z₁ : Phase, f s z₁ * aK z₁ ∂volume ≤
      Cρ0 * m14CutoffCoreIntegral + 1 := by
    let gpos : Pos → ℝ := fun x => ‖regularisedKernel 2 χ R (x - position z₁')‖
    have haK_eq : aK = fun z₁ : Phase => gpos z₁.1 := by
      funext z₁; simp [aK, gpos, position]
    have hbdd : ∀ x : Pos, ‖gpos x‖ ≤ R ^ (-2 : ℝ) := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _
    have hmeas_g : AEStronglyMeasurable (fun z₁ : Phase => gpos z₁.1) volume := by
      rw [← haK_eq]
      exact h1a
    have hIntF : Integrable (fun z₁ : Phase => f s z₁ * gpos z₁.1) volume := by
      have hb := (hf.classical.integrable s hs).bdd_mul (f := fun z₁ : Phase => gpos z₁.1)
        hmeas_g (Eventually.of_forall fun z₁ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          simpa [gpos] using hbdd z₁.1)
      refine hb.congr (Eventually.of_forall fun z₁ => ?_)
      ring
    have hfub := m14_integral_phase_fst_factor hf hs hIntF
    have hg_eq : ∀ x : Pos, gpos x =
        ‖regularisedKernel 2 χ R (position z₁' - x)‖ := by
      intro x
      simp only [gpos]
      exact m14_regKernel_norm_sub_comm hR x (position z₁')
    calc ∫ z₁ : Phase, f s z₁ * aK z₁
        = ∫ z₁ : Phase, f s z₁ * gpos z₁.1 := by rw [haK_eq]
      _ = ∫ x : Pos, spatialDensity f s x * gpos x := hfub
      _ = ∫ x : Pos, spatialDensity f s x *
            ‖regularisedKernel 2 χ R (position z₁' - x)‖ := by
          congr 1; funext x; rw [hg_eq x]
      _ ≤ Cρ0 * m14CutoffCoreIntegral + 1 :=
          m14_spatialDensity_mul_regKernel_integral_le hf hΦ hT0 hCρ00 hCρ hχ hR hs
            (position z₁')
  have hSecond : ∫ z₁ : Phase, f s z₁ * Efun z₁ ∂volume ≤
      Cρ0 * m14CutoffCoreIntegral + 1 := by
    have hIntE : Integrable (fun z₁ : Phase => f s z₁ * Efun z₁) volume := by
      have hbddE : ∀ z₁ : Phase, ‖Efun z₁‖ ≤ Cρ0 * m14CutoffCoreIntegral + 1 := by
        intro z₁
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hEp z₁
      have hb := (hf.classical.integrable s hs).bdd_mul (f := Efun) h2a
        (Eventually.of_forall fun z₁ => hbddE z₁)
      refine hb.congr (Eventually.of_forall fun z₁ => ?_)
      ring
    have hconstInt : Integrable (fun z₁ : Phase =>
        (Cρ0 * m14CutoffCoreIntegral + 1) * f s z₁) volume :=
      (hf.classical.integrable s hs).const_mul _
    have hmono : ∫ z₁ : Phase, f s z₁ * Efun z₁ ∂volume ≤
        ∫ z₁ : Phase, (Cρ0 * m14CutoffCoreIntegral + 1) * f s z₁ ∂volume := by
      refine integral_mono hIntE hconstInt fun z₁ => ?_
      have hle := mul_le_mul_of_nonneg_right (hEp z₁)
        (le_of_lt (SoftProfileCoulomb.positive_at hf hs z₁))
      simpa [mul_comm] using hle
    have hval : ∫ z₁ : Phase, (Cρ0 * m14CutoffCoreIntegral + 1) * f s z₁ ∂volume =
        Cρ0 * m14CutoffCoreIntegral + 1 := by
      rw [integral_const_mul, m14_vlasov_mass_one hf hΦ hT0 hs, mul_one]
    linarith
  have hH_eq : ∫⁻ z₁ : Phase, ENNReal.ofReal (H z₁) ∂volume =
      ENNReal.ofReal (∫ z₁ : Phase, H z₁ ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hH_int (Eventually.of_forall hH_nn)).symm
  have hreal : ∫ z₁ : Phase, H z₁ ∂volume ≤
      B * (2 * Cρ0 * m14CutoffCoreIntegral + 2) := by
    rw [hH_split]
    have h1 := mul_le_mul_of_nonneg_left hFirst hB0
    have h2 := mul_le_mul_of_nonneg_left hSecond hB0
    nlinarith [h1, h2]
  calc ∫⁻ z₁ : Phase, (ENNReal.ofReal (f s z₁) *
        ‖regularisedPulledBackKernel 2 χ R f Φ s (Φ 0 s z₁) z'‖ₑ) ∂volume
      ≤ ∫⁻ z₁ : Phase, ENNReal.ofReal (H z₁) ∂volume := hlin_le
    _ = ENNReal.ofReal (∫ z₁ : Phase, H z₁ ∂volume) := hH_eq
    _ ≤ ENNReal.ofReal (B * (2 * Cρ0 * m14CutoffCoreIntegral + 2)) :=
        ENNReal.ofReal_le_ofReal hreal

end UniformGeneratorL1Col

section TdOpBoundFromSchur

/-- Uniform Schur bound for any operator representing the regularised
pulled-back kernel: `‖TR t‖ ≤ C` with `C` independent of `R > 0`, `t`, and the
chosen representative `TR`. -/
theorem m14_regTR_norm_le_uniform {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ) (hR : 0 < R)
      (TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))),
      (∀ t ∈ softTimeInterval T0,
        RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) (TR t)) →
      ∀ t ∈ softTimeInterval T0, ‖TR t‖ ≤ M := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m14_isProbabilityMeasure_vlasovMeasure_zero hT0 hf
  obtain ⟨C1, hC10, hrow⟩ := m14_regKernel_row_lintegral_bound hχ hT0 hf hΦ
  obtain ⟨C2, hC20, hcol⟩ := m14_regKernel_column_lintegral_bound hχ hT0 hf hΦ
  refine ⟨max C1 C2, le_trans hC10 (le_max_left _ _), ?_⟩
  intro R hR TR hrep t ht
  have hKm := m14_reg_pulled_measurable hf hΦ hT0 hχ hR ht
  have hrow' : ∀ᵐ z ∂(vlasovMeasure f 0),
      ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal (max C1 C2) := by
    filter_upwards with z
    exact (hrow R hR t ht z).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hcol' : ∀ᵐ z' ∂(vlasovMeasure f 0),
      ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal (max C1 C2) := by
    filter_upwards with z'
    exact (hcol R hR t ht z').trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hC0 : 0 ≤ max C1 C2 := le_trans hC10 (le_max_left _ _)
  have hnorm := pr_norm_of_rep (μ := vlasovMeasure f 0) hKm (hrep t ht) hC0 hC0 hrow' hcol'
  rwa [Real.sqrt_mul_self hC0] at hnorm

/-- Uniform operator-norm bound on `Td N` from its kernel representation. -/
theorem m14_TdOpBound_of_rep {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {T : ℝ}
    (hT0 : 0 < T0) (hT : T ≤ T0) (hσ0 : 0 < σ) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTdRep : ∀ N : ℕ, ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td N r)) :
    ExactCoulombTdOpBound (f := f) Td T := by
  obtain ⟨M, hM0, hM⟩ := m14_regTR_norm_le_uniform hχ hT0 hf hΦ
  refine ⟨M, hM0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  intro r hr
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hrT0 : r ∈ softTimeInterval T0 := ⟨hr.1, hr.2.trans hT⟩
  exact hM (softCutoffScale σ N) hR (Td N) (hTdRep N) r hrT0

/-- Time continuity of `Td N` from its kernel representation. -/
theorem m14_Td_continuousOn_of_rep {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {T : ℝ}
    (hT0 : 0 < T0) (hT : T ≤ T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTdRep : ∀ N : ℕ, ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td N r)) :
    ∀ᶠ N : ℕ in atTop, ContinuousOn (Td N) (Set.Icc (0 : ℝ) T) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hcont := m14_regTR_continuousOn hf hΦ hT0 hχ hR (hTdRep N)
  exact hcont.mono (fun r hr => ⟨hr.1, hr.2.trans hT⟩)

end TdOpBoundFromSchur

section FinalShellReductionClosed

/-- **Frozen projection bound reduced to the regularised shell estimate.**
All generator/operator-norm/continuity inputs are now derived from the
`Pkernel` representation and the generator kernel representation; the only
remaining analytic hypothesis is the regularised `eq:U` shell estimate
`ExactCoulombTruncatedShellHSBound`. -/
theorem exactCoulomb_projection_bound_of_shell_soft
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (P : ℕ → ℝ → ℝ → Phase → Phase → ℝ)
    (Td : (N : ℕ) → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ud : (N : ℕ) → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P N s t) (P_R (Ud N) s t))
    (hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => P N s t p.1 p.2))
    (hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |P N s t z z'| ≤ CP / softCutoffScale σ N)
    (hTdRep : ∀ N : ℕ, ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td N r))
    (hUdProp : ∀ N : ℕ, IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ) (Td N) (Ud N))
    (hShell : ExactCoulombTruncatedShellHSBound (σ := σ) (f := f) Td T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
          (fun z z' =>
            kernelComposition (vlasovMeasure f 0) (P N s t)
                (projectionDifferenceKernel χ f Φ σ N s) z z' +
              kernelComposition (vlasovMeasure f 0)
                (transposedKernel (projectionDifferenceKernel χ f Φ σ N s))
                (P N s t) z z'))
          ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  have hTdCont := m14_Td_continuousOn_of_rep hT0 hT hχ hf hΦ Td hTdRep
  have hTdOp := m14_TdOpBound_of_rep hT0 hT hσ0 hχ hf hΦ Td hTdRep
  exact exactCoulomb_projection_bound_of_shell hTpos hT hσ0 hσ6 hT0 hχ hf hΦ
    P Td Ud hPrep hPcont hPbdd hTdRep hUdProp hTdCont hTdOp hShell

end FinalShellReductionClosed
