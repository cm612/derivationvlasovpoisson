module

public import RieszChaos.ProofsB.ZeroSub.ZsrDerivativeSection
public import RieszChaos.ProofsB.ZeroSub.ZsrDerivative
public import RieszChaos.ProofsB.ZeroSub.ZsrTerminal

/-! # Fixed-scale phase and terminal estimates for the Dyson correction -/
@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {K : ℝ → Phase → Phase → ℝ}

set_option maxHeartbeats 400000 in
/-- The same constant bounds the correction and its terminal derivative,
together with their first phase derivatives. -/
theorem zsr_correction_jets (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hGc : Continuous G)
    {M L W A : ℝ} (hM : ∀ r, ‖G r‖ ≤ M) (hL : 0 ≤ L) (hW : 0 ≤ W) (hA : 0 ≤ A)
    {w : Phase → ℝ} (hw : MemLp w 2 μ) (hw0 : ∀ z, 0 ≤ w z)
    (hwB : ‖hw.toLp w‖ ≤ W)
    (hv : ∀ r (x : Phase × Phase), |K r x.1 x.2| ≤ A * w x.1 * w x.2)
    (hd : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun y : Phase × Phase => K r y.1 y.2) x‖ ≤ A * w x.1 * w x.2) :
    let U := Real.exp (M * L)
    let C := A * L + (2 * A * A * U * W ^ 2) * L ^ 2 + (A + (2 * A * A * U * W ^ 2) * L)
    0 ≤ C ∧ ∀ s t, |t - s| ≤ L → ∀ x : Phase × Phase,
      |kpC hK G t s x.1 x.2| ≤ C * w x.1 * w x.2 ∧
      ‖fderiv ℝ (fun y : Phase × Phase => kpC hK G t s y.1 y.2) x‖ ≤ C * w x.1 * w x.2 ∧
      |zsrTerminalC hK G s t x| ≤ C * w x.1 * w x.2 ∧
      ‖fderiv ℝ (zsrTerminalC hK G s t) x‖ ≤ C * w x.1 * w x.2 := by
  dsimp only
  let U := Real.exp (M * L)
  let B := 2 * A * A * U * W ^ 2
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hM0 := (norm_nonneg (G 0)).trans (hM 0)
  have hU (r r' : ℝ) (hr : |r-r'| ≤ L) : ‖pr_U G r r'‖ ≤ U :=
    (pr_U_norm_le hGc hM r' r).trans
      ((mul_le_mul ContinuousLinearMap.norm_id_le
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr hM0)) (Real.exp_pos _).le zero_le_one).trans_eq
        (one_mul U))
  have hsec (r : ℝ) (z : Phase) :
      ‖kpSec hK r z‖ ≤ A * W * w z ∧ ‖kpSecL hK r z‖ ≤ A * W * w z := by
    have h := zsr_sections_le hK hw hw0 hA (fun r z y => hv r (z, y)) r z
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwB hA) (hw0 z)
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  have hb (r r' : ℝ) (x : Phase × Phase) (hr : |r-r'| ≤ L) :
      |kpB hK G r r' x.1 x.2| ≤ B * w x.1 * w x.2 := by
    unfold kpB
    have hu := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hU r r' hr) (hsec r' x.2).2 (norm_nonneg _) hU0)
    have hm := mul_le_mul (hsec r x.1).1 hu (norm_nonneg _)
      (mul_nonneg (mul_nonneg hA hW) (hw0 x.1))
    refine (abs_real_inner_le_norm _ _).trans (hm.trans ?_)
    have e : (A * W * w x.1) * (U * (A * W * w x.2)) =
        (A * A * U * W ^ 2) * w x.1 * w x.2 := by ring
    rw [e]
    have hhalf : A * A * U * W ^ 2 ≤ B := by dsimp [B]; nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (hw0 x.1)) (hw0 x.2)
  have hbd (r r' : ℝ) (x : Phase × Phase) (hr : |r-r'| ≤ L) :
      ‖kpBd hK G r r' x‖ ≤ B * w x.1 * w x.2 := by
    refine (zsr_kpBd_le hK hw hw0 hA hA hU0 (fun r z y => hv r (z,y)) hd (hU r r' hr) x).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hw0 x.2)
    apply mul_le_mul_of_nonneg_right _ (hw0 x.1)
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hW).2 hwB) (by positivity)
  refine ⟨by positivity, fun s t hst x => ?_⟩
  have hcv := zsr_kpC_le hK hA (mul_nonneg hA hW) hU0 hL hw0
    (fun r z y => hv r (z,y)) hsec hU hst x.1 x.2
  have hcd := zsr_fderiv_kpC_le hK hGc hM hw0 hA hB0 hL hd hbd hst x
  have ht := zsr_terminalC_jet_le hK hGc hM hw0 hB0 hv hd hb hbd hst x
  have h1 : A * L + (A * W) * (U * (A * W)) * L ^ 2 ≤ A * L + B * L ^ 2 := by
    dsimp [B]
    have hhalf : 0 ≤ (A * A * U * W^2) * L^2 := by positivity
    nlinarith
  have h2 : A * L + B * L ^ 2 ≤ A * L + B * L ^ 2 + (A + B * L) := by
    have : 0 ≤ A + B * L := by positivity
    linarith
  have h3 : A + B * L ≤ A * L + B * L ^ 2 + (A + B * L) := by
    have : 0 ≤ A * L + B * L ^ 2 := by positivity
    linarith
  have mulw (a b : ℝ) (h : a ≤ b) : a * w x.1 * w x.2 ≤ b * w x.1 * w x.2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hw0 x.1)) (hw0 x.2)
  exact ⟨hcv.trans (mulw _ _ (h1.trans h2)), hcd.trans (mulw _ _ h2),
    ht.1.trans (mulw _ _ h3), ht.2.trans (mulw _ _ h3)⟩

#print axioms zsr_correction_jets

end RieszChaos.ProofsB
