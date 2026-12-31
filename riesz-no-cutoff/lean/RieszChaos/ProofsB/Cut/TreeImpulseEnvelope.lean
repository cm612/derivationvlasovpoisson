module

public import RieszChaos.ProofsB.Cut.RepSymMoment
public import RieszChaos.ProofsB.Cut.RepUniform
public import RieszChaos.ProofsB.Cut.ForestMarked
public import RieszChaos.ProofsB.Cut.TrpRepeated

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Both ordinary laws give a global polynomial bound on the unsigned
impulse in its initial two marks. -/
theorem cut_tree_impulse_envelope (D : CutTrial) (hD : cut_forest_ordinary D) :
    ∃ k : ℕ, ∃ A e : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
    let P := cut_triple_abs_visit D n N s i j
    Measurable P ∧ ∀ Z, |P Z| ≤ A * (N:ℝ)^e *
      (japaneseBracket (Z i)^k + japaneseBracket (Z j)^k) := by
  rcases hD with hD | ⟨_,hf,a,ha,he⟩
  · obtain ⟨A,hA,H⟩ := cut_repeat_score_envelope_uniform D.hα hD.1.toBaseProfile D.hχ D.hrow D.flow
    refine ⟨0,A,(D.row.a:ℝ)*D.α,hA,?_⟩
    intro N hN s hs n hn i j hij P
    let h := signH D.row N
    have hh := (signH_pos D.row hN).le
    have hm := (cut_triple_raw_measurable D n N s hN
      (cut_triple_symbol_continuous D N hN).measurable i j).abs
    refine ⟨?_,?_⟩
    · have heq : P = fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s i j u Z| := by
        funext Z
        exact intervalIntegral.integral_of_le hh
      rw [heq]
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).measurable
    · intro Z
      have heq : P Z = ∫ u in (0:ℝ)..h,
          |cutPredictedSymbol (velocityScore D.g) D.χ D.row D.flow n s i j u Z| := by
        simp only [P,cut_triple_abs_visit,h,intervalIntegral.integral_of_le (signH_pos D.row hN).le]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        have htime : s + u ∈ profileTimeInterval D.T :=
          ⟨add_nonneg hs.1 hu.1.le, add_le_add hs.2 (hu.2.trans (signH_le_one D.hrow hN))⟩
        simp [cut_raw,cutPredictedSymbol,hD.2.2 N,flowClamp_eq_of_mem htime]
      rw [heq, pow_zero,pow_zero]
      exact (H n N hN s hs i j Z).trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  · exact cut_repeat_sym_envelope D hf (fun N => (he N).symm ▸ ha) ⟨a,he⟩

end RieszChaos.ProofsB
