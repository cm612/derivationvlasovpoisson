module
public import RieszChaos.ProofsB.Cut.PathTail

public import RieszChaos.ProofsB.Cut.ForestTimeAverage

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

theorem cut_path_visit_square_tail (D : CutTrial) (hamp : cut_path_amplitude_at D) (ht : cut_path_tail_at D)
    {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j →
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal ((∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2)
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  obtain ⟨B,hB,H⟩ := cut_path_second_tail D hamp ht hδ P
  refine ⟨B+B,add_nonneg hB hB,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn i j hij
  let μ := (productLaw (D.F N) s N).restrict (cut_tri_good_marks D s N δ)ᶜ
  let F := fun Z u => cut_raw D n N s i j u Z
  have hF : Measurable (Function.uncurry F) := cut_triple_raw_measurable D n N s hN
    (cut_triple_symbol_continuous D N hN).measurable i j
  have hp : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s ⟨hs.1,by linarith [hs.2]⟩
  have hμ : IsFiniteMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact cut_forest_time_average μ (signH_pos D.row hN).le (signH_le_one D.hrow hN) F hF
    (H s hs n hn i j hij)

end RieszChaos.ProofsB
