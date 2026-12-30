module

public import RieszChaos.ProofsB.VarSup.ProcessForcePower
public import RieszChaos.ProofsB.VarSup.ProcessFieldMajorant
public import RieszChaos.Proofs.BeApply
public import RieszChaos.Main.ProcessData

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

/-- The force norm plus a nonnegative constant is a uniform pair majorant
at all profile times. -/
theorem varSup_pair_weight {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hf : BaseProfile α T f)
    (D : LinearisedData α T f) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T,
      VarSupPairWeight (vlasovMeasure f s)
        (fun x y => ‖rieszKernel α (position x - position y)‖ + C) M := by
  obtain ⟨B, hB, hforce⟩ := varSup_force_power hα hα2 hf
  let F (x y : Phase) := ‖rieszKernel α (position x - position y)‖
  let W (x y : Phase) := F x y + C
  let q : ℝ := (7/5 : ℝ)
  let c := (2 : ℝ) ^ q
  let A := c * (B + C ^ q)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hA : 0 ≤ A := mul_nonneg hc (add_nonneg hB (Real.rpow_nonneg hC q))
  refine ⟨A ^ (5/7 : ℝ), Real.rpow_nonneg hA _, ?_⟩
  intro s hs
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure D.frame hs
  have hnonneg (x y : Phase) : 0 ≤ W x y := add_nonneg (norm_nonneg _) hC
  have hsymm (x y : Phase) : W x y = W y x := by
    dsimp [W,F]
    rw [← neg_sub (position y) (position x), rieszKernel_neg, norm_neg]
  have hm : Measurable (fun p : Phase × Phase => (W p.1 p.2) ^ q) :=
    ((((Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.fst.sub measurable_snd.fst)).norm).add measurable_const).pow_const _
  have hmrow (x : Phase) : Measurable (fun y => (W x y)^q) := Measurable.of_uncurry_left (f := fun x y => (W x y)^q) hm
  have hdom (x y : Phase) : (W x y)^q ≤ c * ((F x y)^q + C^q) := by
    let d := max (F x y) C
    have hF : 0 ≤ F x y := norm_nonneg _
    have hd : 0 ≤ d := hC.trans (le_max_right _ _)
    have hWd : W x y ≤ 2 * d := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hpow : d ^ q ≤ (F x y)^q + C^q := by
      rcases le_total (F x y) C with h | h
      · rw [show d = C from max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hF _)
      · rw [show d = F x y from max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hC _)
    calc
      _ ≤ (2 * d)^q := Real.rpow_le_rpow (hnonneg x y) hWd (by norm_num [q])
      _ = c * d^q := Real.mul_rpow (by norm_num) hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc
  have hrow (x : Phase) : Integrable (fun y => (W x y)^q) μ ∧
      (∫ y, (W x y)^q ∂μ) ≤ A := by
    have h₀ : Integrable (fun y => (F x y)^q) μ := (hforce s hs x).1
    have h₁ : Integrable (fun y => c * ((F x y)^q + C^q)) μ :=
      (h₀.add (integrable_const (C^q))).const_mul c
    have h₂ : Integrable (fun y => (W x y)^q) μ :=
      h₁.mono' (hmrow x).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg x y) q)]
        exact hdom x y)
    refine ⟨h₂, (integral_mono h₂ h₁ (hdom x)).trans ?_⟩
    rw [integral_const_mul, integral_add h₀ (integrable_const (C^q)), integral_const,
      probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hforce s hs x).2 le_rfl) hc
  have hprod : Integrable (fun p : Phase × Phase => (W p.1 p.2)^q) (μ.prod μ) :=
    Proofs.be_prod_of_row hm (fun p => Real.rpow_nonneg (hnonneg p.1 p.2) q) hrow
  refine ⟨hnonneg, fun x => (hrow x).1, ?_, hprod, ?_⟩
  · intro y
    change Integrable (fun x => (W x y)^q) μ
    exact (hrow y).1.congr (ae_of_all _ fun x => congrArg (fun r : ℝ => r ^ q) (hsymm y x))
  · change (∫ p : Phase × Phase, (W p.1 p.2)^q ∂μ.prod μ) ≤ (A ^ (5/7 : ℝ)) ^ q
    rw [← Real.rpow_mul hA, show (5/7 : ℝ) * q = 1 by norm_num [q], Real.rpow_one,
      integral_prod _ hprod]
    calc
      _ ≤ ∫ _ : Phase, A ∂μ :=
        integral_mono (Integrable.integral_prod_left hprod) (integrable_const A) (fun x => (hrow x).2)
      _ = A := by rw [integral_const, probReal_univ, one_smul]

end RieszChaos.ProofsB
