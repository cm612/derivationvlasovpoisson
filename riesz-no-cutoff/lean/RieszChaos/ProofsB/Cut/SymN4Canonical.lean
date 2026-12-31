module

public import RieszChaos.ProofsB.Cut.SymN4CanonicalFixed
public import RieszChaos.ProofsB.Cut.SymZSecond
public import RieszChaos.ProofsB.Cut.SymE2U
public import RieszChaos.ProofsB.Cut.SymMidJetsCanonical
public import RieszChaos.ProofsB.Cut.SymMidMomentsRow

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Set

theorem cut_sym_Z_second (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) :
    UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => midRawL2 D.g s (cut_sym_raw_Z D R (N:=N) (expScalesCoulomb z) s))
      (fun z N => (expScalesCoulomb z).L N * midU (expScalesCoulomb z) N) := by
  let hs := shellMidScaleDataCoulomb
  have hd (z : ℝ) (_ : z ∈ cut_coul_midpoint_window) :
      (expScalesCoulomb z).d ≤ 2-(2:ℝ) := by norm_num [expScalesCoulomb,expScales]
  exact cut_sym_Z_second_of_rows D R h (cut_sym_fixed_all D R h) hs (fun _ _ => le_rfl)
    (cut_sym_M3_base_of_moments hs D R h hd) (fun _ => cut_sym_primitive_row D R h hs hd)

theorem cut_sym_E2_U_all (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) :
    cut_sym_shift_part D R 2 := by
  let hs := shellMidScaleDataCoulomb
  have hd (z : ℝ) (_ : z ∈ cut_coul_midpoint_window) :
      (expScalesCoulomb z).d ≤ 2-(2:ℝ) := by norm_num [expScalesCoulomb,expScales]
  exact cut_sym_E2_U D R h (cut_sym_fixed_all D R h)
    (cut_sym_M3_base_of_moments hs D R h hd) (fun _ => cut_sym_primitive_row D R h hs hd)

end RieszChaos.ProofsB
