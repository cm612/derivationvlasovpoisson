module

public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageLipschitz

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter

/-- Initial phase truncation and one-row closeness give a polynomial
envelope for both independent and predicted relative speeds. -/
theorem cut_tri_predicted_speed {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ u ∈ Icc 0 (signH row N), ∀ (V : ℝ), ‖Z i‖ ≤ V → ‖Z j‖ ≤ V →
        ‖velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
          velocity (predictedPath α χ row flow.Φ n s N i j j u Z)‖ ≤ C * (1 + V) := by
  let K := vlasovFieldLipConst (α := α) (T := T) (f := f) hf
  have hK : 0 ≤ K := zero_le_one.trans (vlasovFieldLipConst_one_le hf)
  refine ⟨1 + 2 * Real.exp K, by positivity, ?_⟩
  filter_upwards [cut_repeat_predicted_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_row_scales row hrow 0, eventually_ge_atTop (1 : ℕ)] with N hclose hsmall hN
  intro s hs n hn i j Z hij hgood u hu V hi hj
  let W := velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
    velocity (predictedPath α χ row flow.Φ n s N i j j u Z)
  let I := velocity (independentPath flow.Φ s u (Z i)) - velocity (independentPath flow.Φ s u (Z j))
  have hW : ‖W - I‖ ≤ signW row N / 8 :=
    ((hclose s hs n hn i j Z hij hgood u hu).2.trans hsmall.2.2.1)
  have hW₁ : signW row N ≤ 1 := by
    have he : 0 ≤ (row.w : ℝ) := by
      rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
    unfold signW lengthScale
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (neg_nonpos.mpr he)
  have hu1 := hu.2.trans (signH_le_one hrow hN)
  have hI : ‖I‖ ≤ Real.exp K * (2 * V) := by
    have h₀ := S5TwoPreimage.norm_independentPath_sub_le_exp flow.characteristic hs hf.hT.le
      (u := u) hu.1 hu1 hK (vlasovFieldLipConst_lip hf) (Z i) (Z j) u ⟨hu.1, le_rfl⟩
    have hV : ‖Z i - Z j‖ ≤ 2 * V := (norm_sub_le _ _).trans ((add_le_add hi hj).trans_eq (by ring))
    have hE : Real.exp (K*u) ≤ Real.exp K := Real.exp_le_exp.mpr
      (by simpa using mul_le_mul_of_nonneg_left hu1 hK)
    calc
      _ ≤ ‖independentPath flow.Φ s u (Z i) - independentPath flow.Φ s u (Z j)‖ :=
        S5Perturb.norm_velocity_le_norm_phase _
      _ ≤ _ := h₀.trans (mul_le_mul hE hV (norm_nonneg _) (Real.exp_nonneg _))
  have hV := (norm_nonneg (Z i)).trans hi
  change ‖W‖ ≤ _
  calc
    _ = ‖W - I + I‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by
      nlinarith only [hW,hW₁,hI,hV,Real.exp_nonneg K])

end RieszChaos.ProofsB
