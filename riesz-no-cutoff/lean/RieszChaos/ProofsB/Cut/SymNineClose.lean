module
public import RieszChaos.ProofsB.Cut.SymNineTail
public import RieszChaos.ProofsB.Cut.SymNineTrial
public import RieszChaos.ProofsB.Cut.SymNineFixed
public import RieszChaos.ProofsB.Cut.SymNineResidual
public import RieszChaos.ProofsB.Cut.SymShiftAll
public import RieszChaos.ProofsB.Cut.SymE1Uniform
public import RieszChaos.ProofsB.Cut.SymMidMomentsClose

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory

set_option maxHeartbeats 750000 in
theorem cut_sym_nine_input (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) :
    cut_nine_input D (cut_nine_symbol_source D.T D.g (D.a 0) D.χ R) := by
  let q : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  have hd : ∀ z∈cut_coul_midpoint_window, (expScalesCoulomb z).d ≤ 2-2 := by
    intro z _
    change (0:ℝ) ≤ 2-2
    norm_num
  have hd0 : ∀ z∈cut_coul_midpoint_window, (expScalesCoulomb z).d = 0 := fun _ _ => rfl
  let P (z : ℝ) (N : ℕ) := cut_sym_raw_P D R (N:=N) (expScalesCoulomb z)
  let Z (z : ℝ) (N : ℕ) := cut_sym_raw_Z D R (N:=N) (expScalesCoulomb z)
  let W (z : ℝ) (N : ℕ) := cut_sym_raw_W D R (N:=N) (expScalesCoulomb z)
  have hE := cut_sym_e1 D R h q hd0 (cut_sym_p_fixed D R h)
    (cut_sym_M3_base_of_moments q D R h hd)
  obtain ⟨hI,hR⟩ := cut_sym_nine_residual D R h hE.2 (cut_sym_shift_all D R h)
  obtain ⟨hB,hW,hP⟩ := cut_sym_n9_moments D R h q hd0
  refine ⟨?_,P,Z,W,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z hz N s hs
    rw [h.law N]
    by_cases hn : 2 ≤ N
    · have hr : 0 < (expScalesCoulomb z).r N := by
        have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
        simp only [expScalesCoulomb,expScales,lengthScale]
        positivity
      exact (cut_sym_B_integrable D R h N hr hs).2.1
    · let U := cut_nine_symbol_source D.T D.g (D.a 0) D.χ R
      have hzero : cut_nine_B U z N s = (0 : Config N → ℝ) := by
        funext X
        exact pairKernelAverage_of_le_one (by omega) (U z N s) X
      rw [hzero]
      exact integrable_zero (Config N) ℝ (productLaw D.g s N)
  · filter_upwards [hE.1,hI,mid_physical_scales_eventually q] with N h₁ h₂ hp z hz
    obtain ⟨hreg,hfixed,hb⟩ := cut_sym_nine_fixed D R h _ (hp z hz)
      (fun s hs => ⟨h₁ z hz s hs,h₂ z hz s hs⟩)
    rw [h.law N]
    exact ⟨hreg.smoothP,hreg.smoothZ,hfixed,fun s hs =>
      ⟨(hb s hs).1.aestronglyMeasurable,(hb s hs).2.2⟩⟩
  · simp_rw [h.law]
    exact hB
  · simp_rw [h.law]
    exact hW
  · simp_rw [h.law]
    exact cut_sym_Z_second D R h
  · simp_rw [h.law]
    exact cut_sym_nine_tail D R h (cut_sym_fixed_all D R h)
      (fun _ hη => cut_sym_primitive_row D R h q hd hη)
  · simp_rw [h.law]
    exact hR
  · simp_rw [h.law]
    exact hP

theorem cut_sym_mid_closed : cut_symbol_mid_truncated :=
  cut_nine_symbol_close (cut_sym_nine_trial cut_sym_nine_input)

end RieszChaos.ProofsB
