module

public import RieszChaos.ProofsB.Cut.SymComplementClose
public import RieszChaos.ProofsB.Cut.SymComplementOuterRows
public import RieszChaos.ProofsB.Cut.SymMidJetsRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 610000 in
theorem cut_sym_complement_inner_rows (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (hp : ∀ ε > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ r l s : ℝ, 0 < r → r ≤ l → l ≤ 1 →
      s ∈ Icc 0 D.T → mthree_primitive_jets (cut_sym_p D R N r l s)
        (mthree_moment_envelope 2 (C*(N:ℝ)^ε) r l D.flow.Φ s) (2*(l/r))) (sourceJ : Bool) :
    cut_sym_M3_inner_rows (K := cut_coul_midpoint_window) expScalesCoulomb D R sourceJ := by
  intro η hη
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  obtain ⟨Q,hQ,H⟩ := cut_sym_complement_mark_uniform D R h hsc (fun _ _ => le_rfl)
    hp hη
  refine ⟨4*Q,by positivity,H.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr,hrh,E,hjets,hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q*(N:ℝ)^η := by positivity
  have hR : ‖midRieszCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro B
    rw [mid_riesz_norm,one_mul]
  obtain ⟨hgC,hgm,hHm,hMm,⟨B,A,hB,hA,hgb,hHb,hMb⟩,hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh) midRieszCLM hR sourceJ
  refine ⟨hgm,hgC,hHm,hMm,⟨A,hA,hMb⟩,?_,?_⟩
  · simpa only [mul_assoc] using hj.hess_mass
  · simpa only [mul_assoc] using hj.third_mass

set_option maxHeartbeats 620000 in
theorem cut_sym_complement_part_of_jets (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (hp : ∀ ε > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ r l s : ℝ, 0 < r → r ≤ l → l ≤ 1 →
      s ∈ Icc 0 D.T → mthree_primitive_jets (cut_sym_p D R N r l s)
        (mthree_moment_envelope 2 (C*(N:ℝ)^ε) r l D.flow.Φ s) (2*(l/r)))
    (hc : ∀ᶠ N : ℕ in atTop, ∀ r l s : ℝ, 0 < r → 0 < l → l ≤ 1 → s ∈ Icc 0 D.T →
      ∀ i : Phase, (∫ j, cut_sym_p D R N r l s i j ∂vlasovMeasure D.g s) = 0) (sourceJ : Bool) :
    cut_sym_shift_part D R (if sourceJ then 5 else 4) := by
  apply cut_sym_complement_part D R h sourceJ (cut_sym_complement_inner_rows D R h hp sourceJ)
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  exact cut_sym_complement_outer_of_moments hsc D R h (fun _ _ => le_rfl) hp hc sourceJ

end RieszChaos.ProofsB
