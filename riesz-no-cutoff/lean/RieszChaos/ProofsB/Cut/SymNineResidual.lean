module
public import RieszChaos.ProofsB.Cut.SymNineShift
public import RieszChaos.ProofsB.Cut.MixNineResidual

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory

set_option maxHeartbeats 650000 in
theorem cut_sym_nine_residual (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (hE : UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => configL1Norm D.g s (cut_sym_e1_raw D R (expScalesCoulomb z) (N:=N) s))
      (fun z N => midRawResidualScale (expScalesCoulomb z) N))
    (hparts : ∀ m, cut_sym_shift_part D R m) :
    (∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
      Integrable (cut_sym_e2_raw D R (expScalesCoulomb z) (N:=N) s) (productLaw D.g s N)) ∧
    UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s =>
        configL1Norm D.g s (cut_sym_e1_raw D R (expScalesCoulomb z) (N:=N) s) +
        configL1Norm D.g s (cut_sym_e2_raw D R (expScalesCoulomb z) (N:=N) s))
      (fun z N => midRawResidualScale (expScalesCoulomb z) N +
        midD (expScalesCoulomb z) N / (expScalesCoulomb z).h N) := by
  have H := cut_sym_nine_shift D R h hparts
  let q : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  constructor
  · obtain ⟨_,_,hi⟩ := H 1 one_pos
    exact hi.mono fun N hN z hz s hs => (hN z hz s hs).1
  intro η hη
  obtain ⟨A,hA,HA⟩ := hE η hη
  obtain ⟨B,hB,HB⟩ := H η hη
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [HA,HB,q.positive_lengths] with N hA' hB' hp z hz s hs
  let a := expScalesCoulomb z
  obtain ⟨hr,hh,hc,hb,hl,he,hν⟩ := hp z hz
  have hres := (mid_residual_scale_positive a N hr hh hc hb hl he hν).1
  have hd : 0 ≤ midD a N/a.h N := by unfold midD; positivity
  let X := configL1Norm D.g s (cut_sym_e1_raw D R a (N:=N) s)
  let Y := configL1Norm D.g s (cut_sym_e2_raw D R a (N:=N) s)
  have hY : 0 ≤ Y := integral_nonneg (fun _ => abs_nonneg _)
  have h₁ : ‖X‖ ≤ A*(N:ℝ)^η*|midRawResidualScale a N| := hA' z hz s hs
  have h₂ : ‖Y‖ ≤ B*(N:ℝ)^η*|midRawResidualScale a N| := by
    rw [Real.norm_eq_abs,abs_of_nonneg hY]
    exact (hB' z hz s hs).2
  refine (norm_add_le X Y).trans ((add_le_add h₁ h₂).trans ?_)
  change _ ≤ (A+B)*(N:ℝ)^η*|midRawResidualScale a N+midD a N/a.h N|
  rw [abs_of_nonneg (add_nonneg hres hd),abs_of_nonneg hres,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) (by positivity)

end RieszChaos.ProofsB
