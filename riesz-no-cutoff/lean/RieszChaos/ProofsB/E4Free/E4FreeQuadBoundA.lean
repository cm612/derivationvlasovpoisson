module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadDecomp
public import RieszChaos.ProofsB.E4Free.E4FreeTimePhys
public import RieszChaos.ProofsB.E4Inc.E4PairResidualSharp
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinal
public import RieszChaos.ProofsB.E4Inc.E4QuadBlockEstimate
public import RieszChaos.ProofsB.E4Inc.E4IncProjectionEmpirical
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair
public import RieszChaos.ProofsB.E4Inc.E4IncPhysBounds
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import RieszChaos.ProofsB.E3Grad.E3GradClosing
public import RieszChaos.ProofsB.E3.RowPkernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform-in-`N` pointwise bound on `‖beG Q‖` with the `d⁻³` scale. -/
theorem physIncrementKernel_beG_uniform_bound
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ t' ∈ softTimeInterval T0,
        ∀ z z' : Phase,
          ‖beG (physIncrementKernel D N s t t') z z'‖ ≤
            C / (softCutoffScale σ N) ^ 3 := by
  obtain ⟨M, hM0, hM⟩ :=
    soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_phase_deriv_bounded
  refine ⟨2 * M * Cp, mul_nonneg (mul_nonneg (by norm_num) hM0) hCp0, ?_⟩
  intro N hN s hs t ht t' ht' z z'
  have hMslice : ∀ w : Phase,
      ‖fderiv ℝ (fun x : Phase => D.Φ 0 s x) w‖ ≤ M := hM s hs
  have hgrad := beG_physIncrementKernel_norm_le_grad D hN hs ht ht'
    hMslice z z'
  have hslice := qKernelD_gradNormKernel_le_record D hN hs ht ht' hCp
    (D.Φ 0 s z) (D.Φ 0 s z')
  calc ‖beG (physIncrementKernel D N s t t') z z'‖
      ≤ M * gradNormKernel (qKernelD D N s t t')
          (D.Φ 0 s z) (D.Φ 0 s z') := hgrad
    _ ≤ M * (2 * Cp / (softCutoffScale σ N) ^ 3) :=
        mul_le_mul_of_nonneg_left hslice hM0
    _ = (2 * M * Cp) / (softCutoffScale σ N) ^ 3 := by ring

/-- Pointwise absolute bound on `forceRepeatedPairSum`. -/
lemma forceRepeatedPairSum_abs_le_e4 {N : ℕ}
    {g L : Phase → Phase → Pos} {Mg ML : ℝ}
    (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML) (Z : Config N) :
    |forceRepeatedPairSum g L N Z| ≤ Mg * ML := by
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsum_abs : |∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| ≤
      (N : ℝ) * (N : ℝ) * (Mg * ML) := by
    calc |∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0|
        ≤ ∑ i : Fin N, |∑ j : Fin N,
            if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            |if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, (Mg * ML) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          by_cases hij : i ≠ j
          · rw [ite_eq_left hij]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hg_bd _ _) (hL_bd _ _) (norm_nonneg _) hMg0)
          · rw [ite_eq_right hij, abs_zero]
            exact mul_nonneg hMg0 hML0
      _ = (N : ℝ) * (N : ℝ) * (Mg * ML) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  unfold forceRepeatedPairSum
  rw [abs_mul, abs_of_nonneg (sq_nonneg ((N : ℝ)⁻¹))]
  have hmul := mul_le_mul_of_nonneg_left hsum_abs (sq_nonneg (N : ℝ)⁻¹)
  calc (N : ℝ)⁻¹ ^ 2 * |∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0|
      ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (N : ℝ) * (Mg * ML)) := hmul
    _ ≤ Mg * ML := by
        by_cases hN0 : N = 0
        · subst hN0
          simp only [Nat.cast_zero, ne_eq, not_true_eq_false, zero_pow two_ne_zero,
            zero_mul, mul_zero]
          exact mul_nonneg hMg0 hML0
        · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
          have hsq : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (N : ℝ)) = 1 := by
            field_simp
          have hstep : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (N : ℝ) * (Mg * ML)) =
              ((N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (N : ℝ))) * (Mg * ML) := by ring
          rw [hstep, hsq, one_mul]

/-- Measurability of `forceRepeatedPairSum` as a function of the
configuration. -/
lemma measurable_forceRepeatedPairSum_e4 {N : ℕ}
    {g L : Phase → Phase → Pos}
    (hgm : Measurable (Function.uncurry g))
    (hLm : Measurable (Function.uncurry L)) :
    Measurable (fun W : Config N => forceRepeatedPairSum g L N W) := by
  unfold forceRepeatedPairSum
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases hij : i ≠ j
  · have hpair : Measurable (fun W : Config N => (W i, W j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have h1 : Measurable (fun W : Config N => g (W i) (W j)) :=
      hgm.comp hpair
    have h2 : Measurable (fun W : Config N => L (W i) (W j)) :=
      hLm.comp hpair
    have hinner : Measurable (fun W : Config N =>
        inner ℝ (g (W i) (W j)) (L (W i) (W j))) :=
      continuous_inner.measurable.comp (h1.prodMk h2)
    simpa [hij] using hinner
  · simp [hij, measurable_const]

/-- Squared `L²` bound for a repeated-pair sum whose force kernel depends
only on one variable, assuming `g` is centred in its second slot. -/
lemma forceRepeatedPairSum_oneVar_field_sq_le
    {N : ℕ} (hN : 2 ≤ N) {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase → Phase → Pos) (G : Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hGm : Measurable G)
    {Mg CG Rg : ℝ} (hMg0 : 0 ≤ Mg) (hCG0 : 0 ≤ CG) (hRg0 : 0 ≤ Rg)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hG_bd : ∀ x : Phase, ‖G x‖ ≤ CG)
    (hG_cent : ∀ x : Phase, ∫ y : Phase, g x y ∂μ = 0)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2)
      (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg) :
    ∫ W : Fin N → Phase,
      (forceRepeatedPairSum g (fun x _ : Phase => G x) N W) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤
      4 * (((N : ℝ)⁻¹) ^ 2 * (80 * CG ^ 2 * Rg) +
        (N : ℝ)⁻¹ * (4 * (CG ^ 2) * Rg) +
        (N : ℝ)⁻¹ * (4 * (CG ^ 2) * Rg)) := by
  classical
  let L : Phase → Phase → Pos := fun x _ => G x
  have hLm : Measurable (Function.uncurry L) := by
    have h1 : Measurable (fun p : Phase × Phase => G p.1) :=
      hGm.comp measurable_fst
    have hfun : Function.uncurry L = fun p : Phase × Phase => G p.1 := by
      funext p
      rfl
    rw [hfun]
    exact h1
  have hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ CG := by
    intro x y
    exact hG_bd x
  have hL_row : ∀ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ≤ CG ^ 2 := by
    intro x
    have hconst : ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ = ‖G x‖ ^ 2 := by
      have hfun : (fun y : Phase => ‖L x y‖ ^ 2) =
          fun _y : Phase => ‖G x‖ ^ 2 := by
        funext y
        rfl
      rw [hfun, integral_const, probReal_univ]
      simp
    rw [hconst]
    exact pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2
  have hL_col : ∀ y : Phase, ∫ x : Phase, ‖L x y‖ ^ 2 ∂μ ≤ CG ^ 2 := by
    intro y
    have hfun : (fun x : Phase => ‖L x y‖ ^ 2) =
        fun x : Phase => ‖G x‖ ^ 2 := by
      funext x
      rfl
    rw [hfun]
    have hint : Integrable (fun x : Phase => ‖G x‖ ^ 2) μ := by
      refine integrable_bdd_prob ((hGm.norm).pow_const 2)
        (C := CG ^ 2) (fun x => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2
    have hmono := integral_mono hint (integrable_const (CG ^ 2))
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2)
    simpa [integral_const, probReal_univ] using hmono
  have hslice_int : ∀ x : Phase, Integrable (fun y : Phase => g x y) μ := by
    intro x
    refine Integrable.of_bound
      (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      Mg ?_
    filter_upwards with y
    exact hg_bd x y
  have hslice_zero : ∀ x : Phase,
      ∫ y : Phase, inner ℝ (g x y) (G x) ∂μ = 0 := by
    intro x
    have hfn : (fun y : Phase => inner ℝ (g x y) (G x)) =
        fun y : Phase => inner ℝ (G x) (g x y) := by
      funext y
      exact real_inner_comm _ _
    rw [hfn, integral_inner (hslice_int x) (G x), hG_cent x]
    simp
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (G x)
  have hhm : Measurable (Function.uncurry h) := by
    have hGleft : Measurable (fun p : Phase × Phase => G p.1) :=
      hGm.comp measurable_fst
    exact continuous_inner.measurable.comp (hgm.prodMk hGleft)
  have hhb : ∀ x y : Phase, |h x y| ≤ Mg * CG := by
    intro x y
    have h1 := abs_real_inner_le_norm (g x y) (G x)
    exact h1.trans (mul_le_mul (hg_bd x y) (hG_bd x) (norm_nonneg _) hMg0)
  have hh_int : Integrable (Function.uncurry h) (μ.prod μ) := by
    refine integrable_bdd_prob hhm (C := Mg * CG) (fun p => ?_)
    exact hhb p.1 p.2
  have hM0 : pairOverallMean μ h = 0 := by
    unfold pairOverallMean
    have hval : (∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)) =
        ∫ x : Phase, ∫ y : Phase, h x y ∂μ ∂μ :=
      integral_prod (fun p : Phase × Phase => h p.1 p.2) hh_int
    rw [hval]
    have hslice : ∀ x : Phase, ∫ y : Phase, h x y ∂μ = 0 := by
      intro x
      simpa only [h] using hslice_zero x
    simp [hslice]
  have hmain := forceRepeatedPairSum_sub_mean_sq_le (N := N) hN (μ := μ)
    g L hgm hLm hMg0 hCG0 (sq_nonneg CG) (sq_nonneg CG) hRg0
    hg_bd hL_bd hg_int hg_le hL_row hL_col
  have hLfun : (fun x y : Phase => inner ℝ (g x y) (L x y)) = h := by
    funext x y
    rfl
  simpa only [L, hLfun, hM0, mul_zero, sub_zero] using hmain

end RieszChaos.ProofsB.E4Inc
