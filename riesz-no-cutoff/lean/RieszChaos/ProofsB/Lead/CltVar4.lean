module

public import RieszChaos.ProofsB.Lead.CltVar3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

lemma clt_sum_cd_ite {n : ℕ} (g : ℝ) (a b : Fin (n + 1)) :
    ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), (if c = a ∧ d = b then g else 0) = g := by
  simp [ite_and, Finset.sum_ite_eq']

lemma clt_sum_cd_ite' {n : ℕ} (g : ℝ) (a b : Fin (n + 1)) :
    ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), (if c = b ∧ d = a then g else 0) = g := by
  simp [ite_and, Finset.sum_ite_eq']

section Vtot

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}

/-- The total conditional variance equals the centred quadratic form plus its mean. -/
lemma clt_Vtot {n : ℕ} (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (Z : Fin (n + 1) → X) :
    ∑ k : Fin (n + 1), (((n : ℝ) + 1)⁻¹) ^ 2 * ∫ x, cltT (fun y => H y x) (k : ℕ) Z ^ 2 ∂μ
      = cltSig μ H Z + (((n : ℝ) + 1)⁻¹) ^ 2 * (∑ a : Fin (n + 1), cltW a a) * cltVN μ H := by
  simp only [clt_sq_integral hm hL0 hb]
  rw [← Finset.mul_sum]
  have hsw : ∑ k : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      (if (a : ℕ) < (k : ℕ) ∧ (b : ℕ) < (k : ℕ) then cltG μ H (Z a) (Z b) else 0)
      = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), cltW a b * cltG μ H (Z a) (Z b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold cltW
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  rw [hsw]
  have hG : ∀ a b : Fin (n + 1), cltG μ H (Z a) (Z b) =
      cltF μ H a b Z + (if a = b then cltVN μ H else 0) := fun a b => by
    unfold cltF
    ring
  simp only [hG, mul_add, Finset.sum_add_distrib]
  have hd : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), cltW a b * (if a = b then cltVN μ H else 0)
      = (∑ a : Fin (n + 1), cltW a a) * cltVN μ H := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [mul_ite]
  rw [hd]
  unfold cltSig
  ring

/-- Sum bound for the coefficient `cltBeta`. -/
lemma clt_beta_sum {n : ℕ} (R g2 : ℝ) (hg2 : 0 ≤ g2) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
      cltBeta R g2 a b c d ≤ ((n : ℝ) + 1) * R ^ 2 + 2 * ((n : ℝ) + 1) ^ 2 * g2 := by
  have hA : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
      (if a = b ∧ c = a ∧ d = a then R ^ 2 else 0) = ((n : ℝ) + 1) * R ^ 2 := by
    have h : ∀ a b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
        (if a = b ∧ c = a ∧ d = a then R ^ 2 else 0) = if a = b then R ^ 2 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp only [true_and, if_true]
        rw [clt_sum_cd_ite (R ^ 2) a a]
      · simp [hab]
    simp only [h]
    simp
  have hpt : ∀ a b c d : Fin (n + 1),
      (if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then g2 else 0) ≤
        (if c = a ∧ d = b then g2 else 0) + (if c = b ∧ d = a then g2 else 0) := by
    intro a b c d
    have k1 : 0 ≤ (if c = a ∧ d = b then g2 else 0) := by split_ifs <;> linarith
    have k2 : 0 ≤ (if c = b ∧ d = a then g2 else 0) := by split_ifs <;> linarith
    split_ifs <;> first | linarith | (exfalso; tauto)
  have hB : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
      (if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then g2 else 0)
        ≤ 2 * ((n : ℝ) + 1) ^ 2 * g2 := by
    calc _ ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
          ((if c = a ∧ d = b then g2 else 0) + (if c = b ∧ d = a then g2 else 0)) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
            Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun d _ => hpt a b c d))))
      _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          (∑ c : Fin (n + 1), ∑ d : Fin (n + 1), (if c = a ∧ d = b then g2 else 0)
            + ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), (if c = b ∧ d = a then g2 else 0)) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * ((n : ℝ) + 1) ^ 2 * g2 := by
          simp only [clt_sum_cd_ite, clt_sum_cd_ite', Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  unfold cltBeta
  simp only [Finset.sum_add_distrib]
  linarith

end Vtot

end RieszChaos.ProofsB
