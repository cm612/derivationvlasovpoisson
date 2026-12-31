module

public import RieszChaos.ProofsB.VarSup.ProcessMicroBelow

@[expose] public section
namespace RieszChaos.ProofsB

/-- Independent transport holds above the short-proof threshold as well.
Only the final cutoff in the short proof needs the threshold. -/
theorem cut_outer_target {α T d : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα : IsRieszExponent α) (ha : α ≤ 2)
    (hf : BaseProfile α T f) (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ)
    (hd : 0 < d) (had : d ≤ 2-α) (hd2 : d < 1/2) :
    IndTarget α T d χ f Φ := by
  have h1 := hα.one_lt
  have hm1 : IndM1 α T d χ f Φ :=
    ⟨shl_M1_sup_thm h1 ha hd.le had hd2 hχ hf hΦ,
      shl_M1_L2_thm h1 ha hd.le had hd2 hχ hf hΦ⟩
  have hm2 : IndM2 α T d χ f Φ := shl_M2_weighted (χ := χ) h1 ha hd.le had hd2 hf hΦ
  have hm3 := varSup_grad_m3 hf hα hχ hΦ hd hd2 had
    (varSup_grad_deriv hf hα hχ hΦ (varSup_grad_point hf hα hχ hΦ))
  exact ind_independent_thm hα ha hd had hd2 hχ hf hΦ hm1 hm2 hm3
    (varSup_outer hf hα hχ hΦ hd hd2 (by linarith) hm1 hm3)

end RieszChaos.ProofsB
