module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailField
public import RieszChaos.ProofsB.ECM1UniformOpNorm

/-! # Bounds on the full singular kernel uniform over mixture rows -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}

theorem zsb_full_mass (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (H : ZsbFamily α T f F E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∀ q : ℝ, 0 ≤ q → q ≤ 1/2 →
      let b := fun z : Phase => (F n t z)^(1-q) * ‖rieszKernel α (x-z.1)‖
      Integrable b ∧ (∫ z, b z) ≤ C := by
  obtain ⟨B,hB,hb⟩ := zsb_tail_phase hα hχ le_rfl H
  obtain ⟨A,hA,ha⟩ := H.decay 28
  refine ⟨B + max A 1 * Zmo.zmoI14, add_nonneg hB (mul_nonneg (hA.trans
    (le_max_left _ _)) Zmo.zmoI14_nonneg), fun n hn t ht x q hq hu => ?_⟩
  have hp := (H.trans n hn).positive t ht
  have hm := H.meas n t ht
  obtain ⟨hi,hi'⟩ := Zmo.zmo_int hm hp hA (ha n hn t ht) hq hu
  obtain ⟨hj,hj'⟩ := hb 1 one_pos le_rfl n hn t ht x q hq hu
  rw [Real.one_rpow, mul_one] at hj'
  let b := fun z : Phase => (F n t z)^(1-q) * ‖rieszKernel α (x-z.1)‖
  have hdom : ∀ᵐ z : Phase ∂volume, ‖b z‖ ≤
      (F n t z)^(1-q) * ‖zsbDiff α χ 1 (x-z.1)‖ + (F n t z)^(1-q) := by
    refine Eventually.of_forall fun z => ?_
    have hk := pr_regKernel_bound hα hχ one_pos (x-z.1)
    rw [Real.one_rpow] at hk
    have hz := Real.rpow_nonneg (hp z).le (1-q)
    unfold b
    rw [Real.norm_of_nonneg (mul_nonneg hz (norm_nonneg _)), ← mul_add_one]
    exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans
      (add_le_add le_rfl hk)) hz
  have hbm : Measurable b := (hm.pow_const _).mul
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
  refine ⟨(hj.add hi).mono' hbm.aestronglyMeasurable hdom, ?_⟩
  refine (le_abs_self (∫ z, b z)).trans
    ((norm_integral_le_of_norm_le (hj.add hi) hdom).trans ?_)
  simp only [Pi.add_apply, integral_add hj hi]
  exact add_le_add hj' hi'

theorem zsb_reg_field_le (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (H : ZsbFamily α T f F E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ x : Pos, ‖regularisedRieszField α χ R (F n) t x‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := zsb_full_mass hα hχ H
  refine ⟨B,hB,fun R hR n hn t ht x => ?_⟩
  obtain ⟨hi,hi'⟩ := hb n hn t ht x 0 le_rfl (by norm_num)
  simp only [sub_zero, Real.rpow_one] at hi hi'
  rw [zsb_reg_integral hα hχ hR (H.prob n t ht) (H.meas n t ht)]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun z => ?_)).trans hi'
  have hp := (H.prob n t ht).1 z
  rw [norm_smul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (ecm1_regKernel_le_riesz hχ _ _) hp

#print axioms zsb_full_mass
#print axioms zsb_reg_field_le

end RieszChaos.ProofsB
