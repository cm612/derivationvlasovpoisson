module

public import RieszChaos.ProofsB.Cut.PairRepeat
public import RieszChaos.ProofsB.Cut.RepUniform
public import RieszChaos.ProofsB.Cut.SignedScore

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set

/-- An ordinary score has a global polynomial envelope, including on the
complement of the good and velocity-truncated law. -/
theorem cut_tree_score_pair_envelope (D : CutTrial) (hD : cut_is_score D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ w : ℝ → ℝ,
      (∀ t, |w t| ≤ 1) → ∀ i j : Fin N, i ≠ j → ∀ Z : Config N,
        |cut_pair_term D n N s w i j Z| ≤ K * (N : ℝ) ^ ((D.row.a : ℝ) * D.α) := by
  obtain ⟨K,hK,hcap⟩ := cut_repeat_score_envelope_uniform D.hα hD.1.toBaseProfile D.hχ D.hrow D.flow
  refine ⟨K,hK,?_⟩
  intro n N hN s hs w hw i j hij Z
  let h := signH D.row N
  let F := fun t => cutPredictedSymbol (velocityScore D.g) D.χ D.row D.flow n s i j t Z
  have hh := (signH_pos D.row hN).le
  have hh1 := signH_le_one D.hrow hN
  have hcon := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hIn : IntervalIntegrable (fun t => |cut_raw D n N s i j t Z|) volume 0 h :=
    ContinuousOn.intervalIntegrable (by simpa only [h, uIcc_of_le hh] using hcon)
  have hEq : (∫ t in Ioc 0 h, |cut_raw D n N s i j t Z|) = ∫ t in Ioc 0 h, |F t| := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht' : t ∈ Ioc 0 h := ht
    have hst : s+t ∈ profileTimeInterval D.T :=
      ⟨add_nonneg hs.1 ht'.1.le, add_le_add hs.2 (ht'.2.trans hh1)⟩
    simp [F,cut_raw,cutPredictedSymbol,hD.2.2 N,flowClamp_eq_of_mem hst]
  calc
    _ ≤ ∫ t in Ioc 0 h, |cut_raw D n N s i j t Z| := by
      rw [cut_pair_term, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (S11.integral_le_of_pointwise_le (fun t => ?_) (fun _ => abs_nonneg _) hIn.1)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw t)
    _ ≤ _ := by
      rw [hEq]
      have H := hcap n N hN s hs i j Z
      rwa [intervalIntegral.integral_of_le hh,
        abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at H

/-- A signed product on the complement costs the squared envelope times
its probability. The product is integrable by the repeated estimates. -/
theorem cut_tree_pair_bad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : Set Ω} {P Q : Ω → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : ∀ x, |P x| ≤ A) (hq : ∀ x, |Q x| ≤ B) :
    |∫ x in Gᶜ, P x * Q x ∂μ| ≤ (μ.real Gᶜ) * (A * B) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _x in Gᶜ, A * B ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (integrable_const _)
        (ae_of_all _ fun x => by
          change ‖P x * Q x‖ ≤ A * B
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hp x) (hq x) (abs_nonneg _) hA)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

end RieszChaos.ProofsB
