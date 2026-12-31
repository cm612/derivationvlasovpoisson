module
public import RieszChaos.ProofsB.Cut.PathLip
public import RieszChaos.ProofsB.Cut.PathShell

public import RieszChaos.ProofsB.Cut.TreeRepLocal
public import RieszChaos.ProofsB.Cut.TreeRepSquare

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- A Lipschitz symbol satisfies the deterministic cap on each shell. -/
theorem cut_path_rep_cap (D : CutTrial) (hlip : cut_path_lip_at D)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N) (Z : Config N), i ≠ j → Z ∈ cut_tri_good_marks D s N δ →
    ∀ r > 0, r ≤ signRstar D.row N →
    (∫ u in (0:ℝ)..signH D.row N, cut_tree_shell_raw D n N s i j r u Z) ≤
      (C*(N:ℝ)^η) * r^(-1+(D.row.d:ℝ)) := by
  have hf := cut_path_trial D
  obtain ⟨δ,hδ,C,hC,H⟩ := cut_path_rep_local D hlip hη
  refine ⟨δ,hδ,24*C,by positivity,?_⟩
  filter_upwards [H,cut_path_shell_cap D.hα hf D.frame D.hχ D.hrow D.hd,
    eventually_ge_atTop (1:ℕ)] with N H Hcap hN
  obtain ⟨a,ha,he⟩ := H
  intro s hs n hn i j Z hij hz r hr hr'
  have H' := Hcap s hs n hn i j Z hij hz.1 a (C*(N:ℝ)^η) r (by positivity) hr hr'
    (fun u _ => ha (s+u))
  have heq : (∫ u in (0:ℝ)..signH D.row N, cut_tree_shell_raw D n N s i j r u Z) =
      ∫ u in (0:ℝ)..signH D.row N,
        if r ≤ ‖cut_tree_position D n N s i j u Z‖ ∧ ‖cut_tree_position D n N s i j u Z‖ ≤ 2*r then
          |cutPredictedSymbol a D.χ D.row D.flow n s i j u Z| else 0 := by
    rw [intervalIntegral.integral_of_le (signH_pos D.row hN).le,
      intervalIntegral.integral_of_le (signH_pos D.row hN).le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hui := Ioc_subset_Icc_self hu
    have hi := he s hs n hn i j i Z hij (Or.inl rfl) hz u hui
    have hj := he s hs n hn i j j Z hij (Or.inr rfl) hz u hui
    have heq : cut_raw D n N s i j u Z = cutPredictedSymbol a D.χ D.row D.flow n s i j u Z := by
      simp only [cut_raw, cutPredictedSymbol,hi,hj]
    simp only [cut_tree_shell_raw,heq]
  rw [heq]
  exact H'.trans_eq (by ring)

end RieszChaos.ProofsB
