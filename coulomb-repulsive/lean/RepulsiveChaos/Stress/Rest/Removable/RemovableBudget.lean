module
public import RepulsiveChaos.Stress.Rest.Removable.GatedBudget
public import RepulsiveChaos.Stress.Rest.Removable.Packed

/-!
# R3 in the Tnom form (RS32)

`removable_budget_form_nominal` from `gated_budget_form` (with the jump hypothesis `hJ`) for the test and the majorant.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open StressChord

/-- (RS32) R3 in the Tnom form (`p.T ≤ Tnom`, `k ≤ Tnom`), from `gated_budget_form` for the test and for the majorant. -/
theorem removable_budget_form_nominal (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hJ : JumpTransition sigma B) (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ Tnom : ℝ, p.T ≤ Tnom → (p.k : ℝ) ≤ Tnom →
      ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ b : RemovableBumps, b.Valid p Cb →
      |signedGrowingWork p a m (nominalRemovableTest Tnom b)| +
        |signedGrowingWork p a m (nominalRemovableMajorant Tnom b)| ≤
      C * (1 + Cb) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
      C * ∑ α, nominalRemovalJump Tnom p a m b α := by
  obtain ⟨C1, hC1, hP1⟩ := packed_test
  obtain ⟨C2, hC2, hP2⟩ := packed_majorant
  obtain ⟨C3, hC3, hG⟩ := gated_budget_form sigma B hsigma hsigma' hB hJ
  refine ⟨C3 * (2 + C1 + C2) * (1 + Cb), by positivity, ?_⟩
  intro n p a hσ hBx ha Tnom hpT hkT m hm b hb
  have hk1 : (1 : ℝ) ≤ p.k := by exact_mod_cast ha.valid.2.1
  have hTn1 : 1 ≤ Tnom := hk1.trans hkT
  have hρ : ∀ α, b.removal α ∈ Icc 0 p.T := hb.2.1
  have hsep := hb.2.2.1
  have hX := work_expr_nonneg p a ha
  have hJ0 : 0 ≤ ∑ α, nominalRemovalJump Tnom p a m b α :=
    Finset.sum_nonneg fun α _ => nominalRemovalJump_nonneg Tnom ha.valid a m b α
  obtain ⟨e1, e2⟩ := nominal_eq_gated Tnom b
  rw [e1, e2]
  have h1 := hG p a hσ hBx ha m hm b b.bump Tnom (mul_nonneg hC1.le hCb) hρ (hP1 p Tnom Cb b hpT hTn1 hCb hb)
  have h2 := hG p a hσ hBx ha m hm b (fun _ => positiveBump) Tnom hC2.le hρ (hP2 p Tnom b.center hsep hpT hTn1)
  set X := p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
    p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal
  set J := ∑ α, nominalRemovalJump Tnom p a m b α
  have hs : 0 ≤ C3 * (2 + C1 + C2) := by positivity
  have hq1 : 2 + C2 + C1 * (1 + Cb) ≤ (2 + C1 + C2) * (1 + Cb) * (1 + Cb) := by
    nlinarith [mul_nonneg hC1.le hCb, mul_nonneg hC2.le hCb, mul_nonneg hCb hCb,
      mul_nonneg (mul_nonneg hCb hCb) hC1.le, mul_nonneg (mul_nonneg hCb hCb) hC2.le]
  have hq2 : C1 * Cb + C2 ≤ (2 + C1 + C2) * (1 + Cb) := by
    nlinarith [mul_nonneg hC1.le hCb, mul_nonneg hC2.le hCb]
  have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1 hX) hC3.le
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 hJ0) hC3.le
  nlinarith [k1, k2, h1, h2]

end RepulsiveChaos.StressRest
end
