module

public import RieszChaos.ProofsB.SoftReverse.SdoSpec
public import RieszChaos.ProofsB.SoftReverse.SdoInc
public import RieszChaos.ProofsB.SoftReverse.SdoDefs

/-! # The operator record `sdo_ops` for a general kernel `W` (prefix `sdo_`, step S7) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

/-- The output constant `C''` as a function of the input constant `c = C'` only. -/
noncomputable def sdoC (c : ℝ) : ℝ :=
  1 + c + Real.exp c + c * Real.exp c + c * Real.exp (4 * c)
    + (2 * c + 2 * (c * Real.exp (4 * c)) * c) + (1 + Real.exp c) * (c * Real.exp c)

/-- **Main theorem: the operator record for a general kernel.** -/
theorem sdo_ops : ∀ C' : ℝ, ∃ C'' : ℝ, ∀ (d T : ℝ) (μ : Measure Phase)
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (W : ℝ → Phase → Phase → ℝ),
    SdoKer C' d T μ W → Nonempty (SdyOps C'' d T μ W) := by
  intro C'
  refine ⟨sdoC C', ?_⟩
  intro d T μ _ _ W h
  have hC1 : 1 ≤ C' := h.C'_one
  have hC0 : 0 ≤ C' := by linarith
  have hd0 : 0 < d := h.d_pos
  have hT0 : 0 ≤ T := h.T_pos.le
  have hT1 : T ≤ 1 := h.T_le
  obtain ⟨Tt, hTc, hM, hrep, hfix⟩ := sdo_Tt_exists h
  have hU := sdo_prop_of (μ := μ) (W := W) hT0 hTc hfix hrep
  -- constants
  set E := Real.exp C' with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hCs0 : 0 ≤ C' * Real.exp (4 * C') := by positivity
  have hA0 : 0 ≤ 2 * C' + 2 * (C' * Real.exp (4 * C')) * C' := by positivity
  have hB0 : 0 ≤ (1 + E) * (C' * E) := by positivity
  have hCE0 : 0 ≤ C' * E := by positivity
  have hEge : E ≥ 0 := hE.le
  have hcC : sdoC C' = 1 + C' + E + C' * E + C' * Real.exp (4 * C')
      + (2 * C' + 2 * (C' * Real.exp (4 * C')) * C') + (1 + E) * (C' * E) := by
    simp only [sdoC, hEdef]
  -- bounds for `P` on `[0,T]`
  have hPs0 : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      |M6.kp10P h.wk Tt s t z z'| ≤ C' * Real.exp (4 * C') / d := by
    intro s hs t ht z z'
    refine (sdo_P_sup h hTc hM hrep s hs t ht z z').trans ?_
    apply div_le_div_of_nonneg_right _ hd0.le
    apply mul_le_mul_of_nonneg_left _ hC0
    apply Real.exp_le_exp.mpr
    nlinarith
  refine ⟨{
    Tt := Tt
    U := pr_U Tt
    P := M6.kp10P h.wk Tt
    T_rep := fun s hs => by
      have := hrep s
      rwa [kpProj_of_mem hs] at this
    T_cont := hTc.continuousOn
    T_norm := fun s _ => (hM s).trans (by rw [hcC]; linarith)
    prop := hU
    U_norm := fun t ht s hs => (sdo_U_norm (μ := μ) hTc hM hC0 hT1 ht hs).trans (by
      rw [hcC]; linarith)
    U_sub := fun t ht s hs => (sdo_U_sub (μ := μ) hTc hM hC0 hT1 ht hs).trans (by
      have h1 : C' * E * |t - s| ≤ sdoC C' * |t - s| := by
        rw [hcC]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        linarith
      exact h1)
    U_cont := (sdo_U_cont hTc hM).continuousOn
    P_rep := fun s hs t ht => sdo_P_rep h.wk hTc hM hrep s t
    P_symm := fun _ _ _ _ z z' => sdo_P_symm h.wk _ _ z z'
    P_centred := fun s _ t _ => sdo_P_centred h.wk hTc hM s t
    P_cont := (sdo_P_cont h.wk hTc hM).continuousOn
    P_C1 := fun s _ t _ => sdo_P_C1 h.wk hTc hM s t
    P_diag := fun t _ z z' => sdo_P_diag h.wk t z z'
    P_volterra := sdo_P_volterra h hTc hM hrep
    P_sup := fun s hs t ht z z' => (hPs0 s hs t ht z z').trans (by
      apply div_le_div_of_nonneg_right _ hd0.le
      rw [hcC]; linarith)
    P_sup' := fun s hs t ht z z' => (sdo_P_sup' h hTc hM hrep (fun u hu v hv z0 z1 =>
        hPs0 u hu v hv z0 z1) s hs t ht z z').trans (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg d)
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [hcC]; linarith)
    P_op := fun s hs t ht => (sdo_P_op hTc hM hC0 hT1 hs ht).trans (by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [hcC]; linarith)
    spectral := fun t ht => (sdo_spectral h hTc hU hrep hM (fun s hs t' ht' z0 z1 =>
        hPs0 s hs t' ht' z0 z1) t ht).some
  }⟩

end RieszChaos.ProofsB
