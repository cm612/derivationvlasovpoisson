module
public import RieszChaos.ProofsB.Cut.SymPMoment
public import RieszChaos.ProofsB.Cut.SymMidMomentsSup

@[expose] public section
namespace RieszChaos.ProofsB
open CoulombCutoff RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal

theorem cut_sym_nine_tail (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (hfix : cut_sym_fixed D R)
    (hrow : cut_sym_P_row D R cut_coul_midpoint_window expScalesCoulomb)
    (a : ℝ) (ha : 0 < a) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
      (productLaw D.g s N).real {X : Config N | cut_nine_lambda N/2 <
        |cut_sym_raw_P D R (expScalesCoulomb z) s X|} ≤ C*(N:ℝ)^(-a) := by
  let q : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  have hd : ∀ z∈cut_coul_midpoint_window, (expScalesCoulomb z).d ≤ 2-2 := by
    intro z _
    change (0:ℝ) ≤ 2-2
    norm_num
  have hsup : cut_sym_P_sup D R cut_coul_midpoint_window expScalesCoulomb := by
    intro η hη
    obtain ⟨B,hB,HB⟩ := cut_sym_primitive_sup D R h q hd hη
    refine ⟨B,hB,?_⟩
    filter_upwards [HB] with N hn z hz s hs
    unfold supNorm
    refine iSup₂_le fun i j => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hn z hz s hs i j)
  obtain ⟨C,hC,HC⟩ := cut_sym_P_tail D R h hfix q hrow hsup a ha
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N hN hn z hz s hs
  unfold cut_nine_lambda midCutoffLam
  rw [max_eq_left hn]
  exact hN z hz s hs

end RieszChaos.ProofsB
