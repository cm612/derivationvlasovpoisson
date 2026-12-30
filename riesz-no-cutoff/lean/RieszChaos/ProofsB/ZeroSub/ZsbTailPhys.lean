module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailRows
public import RieszChaos.ProofsB.ZeroSub.ZsbColumn

/-! # Weighted two-particle tail in physical coordinates -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T R t d : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}

theorem zsb_diff_measurable (hχ : SmoothCutoff χ) (hR : 0 < R)
    (h : ZsbSlice α T f) (ht : t ∈ profileTimeInterval T) (hs : Measurable (velocityScore f t)) :
    Measurable (Function.uncurry (linearisedKernel α f t - regularisedLinearisedKernel α χ R f t)) := by
  have hk := pr_rieszKernel_measurable α
  have hr := pr_regKernel_measurable (α := α) hχ hR
  have hm : Measurable (fun p : Phase × Phase => velocityScore f t p.1) := hs.comp measurable_fst
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  exact (hm.inner ((hk.comp (hx.sub hy)).sub
    ((zsb_pr_kernel_field_measurable h ht hk).comp hx))).sub
    (hm.inner ((hr.comp (hx.sub hy)).sub
      ((zsb_pr_kernel_field_measurable h ht hr).comp hx)))

theorem zsb_tail_phys (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hd : d ≤ 2-α)
    (H : ZsbFamily α T f F E) (hS : ∀ n : ℕ, 1 ≤ n → ZsbSlice α T (F n))
    {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ n, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      let μ := vlasovMeasure (F n) t
      let k := fun p : Phase × Phase => (F n t p.1)^(-(2*l)) * (F n t p.2)^(-(2*l)) *
        |linearisedKernel α (F n) t p.1 p.2 - regularisedLinearisedKernel α χ R (F n) t p.1 p.2|
      Integrable k (μ.prod μ) ∧ (∫ p, k p ∂μ.prod μ) ≤ C * R^(1+d) := by
  obtain ⟨B,hB,hb⟩ := zsb_tail_rows hα hχ hd H
  obtain ⟨M,hM,hm⟩ := zsb_weighted_mass H
  obtain ⟨A,hA,ha⟩ := H.score l hl (by linarith)
  refine ⟨A * M * B, by positivity, fun R hR hR' n hn t ht => ?_⟩
  have hp := (H.trans n hn).positive t ht
  have h := hS n hn
  have hf := H.meas n t ht
  haveI : IsProbabilityMeasure (vlasovMeasure (F n) t) := zer_oneParticle_isProb _ (H.prob n t ht)
  let a := fun z => F n t z^(-(3*l))
  let b := fun z y : Phase => F n t y^(-(2*l)) * (‖zsbDiff α χ R (z.1-y.1)‖ +
    ‖rieszField α (F n) t z.1 - regularisedRieszField α χ R (F n) t z.1‖)
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hbm : Measurable (Function.uncurry b) := ((hf.comp measurable_snd).pow_const _).mul
    (((zsb_diff_meas α hχ hR).comp (hx.sub hy)).norm.add
      (((zsb_pr_kernel_field_measurable h ht (pr_rieszKernel_measurable α)).sub
        (zsb_pr_kernel_field_measurable h ht (pr_regKernel_measurable
          (α := α) hχ hR))).comp hx).norm)
  obtain ⟨hi,hi'⟩ := hm n hn t ht (3*l) (by linarith) (by linarith)
  obtain ⟨hj,hj'⟩ := zsb_pair_mass (a := a) (hf.pow_const _) hbm
    (fun z => Real.rpow_nonneg (hp z).le _) (fun z y => mul_nonneg
      (Real.rpow_nonneg (hp y).le _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    hi hi' (B := B * R^(1+d)) (by positivity)
    (fun z => hb R hR hR' n hn t ht z.1 (2*l) (by linarith) (by linarith))
  let k := fun p : Phase × Phase => (F n t p.1)^(-(2*l)) * (F n t p.2)^(-(2*l)) *
    |linearisedKernel α (F n) t p.1 p.2 - regularisedLinearisedKernel α χ R (F n) t p.1 p.2|
  have hkm : Measurable k := (((hf.comp measurable_fst).pow_const _).mul
    ((hf.comp measurable_snd).pow_const _)).mul
    (zsb_diff_measurable hχ hR h ht (H.score_meas n hn t ht)).abs
  have hle : ∀ᵐ p : Phase × Phase ∂(vlasovMeasure (F n) t).prod (vlasovMeasure (F n) t),
      ‖k p‖ ≤ A * (a p.1 * b p.1 p.2) := by
    refine Eventually.of_forall fun p => ?_
    have hz := Real.rpow_nonneg (hp p.1).le (-(2*l))
    have hw := Real.rpow_nonneg (hp p.2).le (-(2*l))
    unfold k linearisedKernel regularisedLinearisedKernel linearisedForceKernel regularisedForceKernel
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hz hw) (abs_nonneg _)), ← inner_sub_right,
      sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((ha n hn t ht).1 p.1) (norm_sub_le _ _) (norm_nonneg _)
        (mul_nonneg hA (Real.rpow_nonneg (hp p.1).le _)))) (mul_nonneg hz hw)).trans ?_
    unfold a b zsbDiff position
    rw [show -(3*l) = -(2*l) + -l by ring, Real.rpow_add (hp p.1)]
    exact le_of_eq (by ring)
  refine ⟨(hj.const_mul A).mono' hkm.aestronglyMeasurable hle, ?_⟩
  refine (le_abs_self (∫ p, k p ∂(vlasovMeasure (F n) t).prod (vlasovMeasure (F n) t))).trans
    ((norm_integral_le_of_norm_le (hj.const_mul A) hle).trans ?_)
  rw [integral_const_mul, mul_assoc (A*M), mul_assoc A]
  exact mul_le_mul_of_nonneg_left hj' hA

#print axioms zsb_diff_measurable
#print axioms zsb_tail_phys

end RieszChaos.ProofsB
