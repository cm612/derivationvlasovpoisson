module
public import RieszChaos.ProofsB.SignCore.SgePathMajorizes

@[expose] public section
open Set Finset

namespace RieszChaos.ProofsB

/-- Enlarge the order-specific bounds of one force update to a common budget
and constant for the next induction step. -/
theorem sge_path_promote {N J t W : ℕ} {ω : Sym2 (Fin N) → ℝ}
    {A B C D : ℝ} (hw : SgeStepWeights ω W C D)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (e : SgePathStep) (row : ScalesRow) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hmW : sgePathBudget J (t+1) ≤ W)
    (p : Fin N) (x : Config N) (P : ℝ → Config N → Phase)
    (hP : ∀ u ∈ Icc 0 (signH row N), ∀ j, 1 ≤ j → j ≤ J →
      ∀ a : Fin j → Fin N × {v : Phase // ‖v‖ ≤ 1},
        ‖iteratedFDeriv ℝ j (P u) x (fun i => Pi.single (a i).1 (a i).2.val)‖ ≤
          (2 + (Fintype.card (OrderedFinpartition j) : ℝ) *
              ((A * e.outputScale row N) * B^j) * ((2*C)^j * D * C)) *
            sgwAn ω (j * sgePathBudget J t + (j * sgePathBudget J t + 1))
              (insert p (sgeDirLabels a))) :
    SgePathMajorizes ω J (sgePathBudget J (t+1))
      (e.outputScale row N * sgePathStepConstant J A B C D) (signH row N) p x P := by
  intro u hu j hj hjJ a
  refine (hP u hu j hj hjJ a).trans ?_
  have hC := zero_le_one.trans hw.one_le
  have hB0 := zero_le_one.trans hB
  have h₁ := sge_path_step_constant_le e row hrow hN hjJ hA hB0 hC hD
  have h₂ := hw.mono (sge_path_budget_step (t := t) hjJ) hmW
    (subset_refl (insert p (sgeDirLabels a)))
  have hC₁ : 0 ≤ 2 + (Fintype.card (OrderedFinpartition j) : ℝ) *
      ((A * e.outputScale row N) * B^j) * ((2*C)^j * D * C) := by
    have hOut : 0 ≤ e.outputScale row N := by
      cases e <;> first | exact zero_le_one | exact (G.linkD_pos row hN).le
    positivity
  exact mul_le_mul h₁ h₂ (hw.wnonneg _ _) (hC₁.trans h₁)

#print axioms sge_path_promote

end RieszChaos.ProofsB
