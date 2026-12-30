module
public import RieszChaos.ProofsB.Cut.PathTail
public import RieszChaos.ProofsB.Cut.ForestVisitDiscard

public import RieszChaos.ProofsB.Cut.ForestSymbolDiscard
public import RieszChaos.ProofsB.Cut.ForestVisitTail

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_visit_tail (D : CutTrial) (hamp : cut_path_amplitude_at D) (htail : cut_path_tail_at D) {δ : ℝ} (hδ : 0 < δ) (P : ℝ) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j k l : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal (|cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z)
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal (K * (N:ℝ)^(-P)) := by
  obtain ⟨K,hK,H⟩ := cut_path_second_tail D hamp htail hδ P
  refine ⟨(K+1)*4,by positivity,?_⟩
  filter_upwards [H,htail hδ P,
    eventually_ge_atTop (1:ℕ)] with N H hp hN
  intro s hs n hn i j k l hij u hu
  refine cut_forest_visit_discard _ (cut_visit_fixed_meas D n N hN s u i j)
    (cut_visit_block_le_four D.row i j k l) hK (by positivity) ?_ (H s hs n hn i j hij u hu)
  rw [Measure.restrict_apply_univ]
  exact hp s hs

end RieszChaos.ProofsB
