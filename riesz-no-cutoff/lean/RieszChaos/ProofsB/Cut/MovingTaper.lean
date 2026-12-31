module

public import RieszChaos.ProofsB.Cut.MovingRaw
public import RieszChaos.ProofsB.Cut.MovingWindow
public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ContDiff

noncomputable def cut_moving_taper (D : CutTrial) (n N : ℕ) (i j : Fin N)
    (t : ℝ) (p : ℝ × Config N) : ℝ :=
  let u := t - p.1
  (1 - u / signH D.row N) *
    ((1 - (1 - smoothExtend D.χ (u / (20 * signm D.row N))) *
      cutSwitch D.χ D.row i j p.2) * cut_moving_raw D n N i j t p)

theorem cut_moving_taper_regular (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N) (i j : Fin N) :
    CutParam (cut_moving_taper D n N i j) := by
  have hu : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => p.1 - p.2.1) :=
    contDiff_fst.sub contDiff_snd.fst
  have hχ : ContDiff ℝ 1 (smoothExtend D.χ) := (contDiff_smoothExtend D.hχ).of_le (by norm_cast)
  have he := contDiff_const (c := (1:ℝ)) |>.sub
    (hχ.comp (hu.div_const (20 * signm D.row N)))
  have hS : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => cutSwitch D.χ D.row i j p.2.2) :=
    (cut_moving_switch D hN i j).comp contDiff_snd.snd
  unfold cut_moving_taper
  refine cut_param_mul (cut_param_smooth (contDiff_const.sub (hu.div_const _)))
    (cut_param_mul (cut_param_smooth ?_) (cut_moving_raw_regular D hf n hN ha i j))
  exact contDiff_const.sub (he.mul hS)

theorem cut_moving_taper_eq (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (p : ℝ × Config N) :
    (∫ u in (0:ℝ)..signH D.row N, cut_moving_taper D n N i j (p.1+u) p) =
    ∫ u in (0:ℝ)..signH D.row N,
      (1-u/signH D.row N) * cutL D.χ D.row (cut_raw D n N) p.1 i j u p.2 := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (signH_pos D.row hN).le] at hu
  have ht : 0 ≤ u / (20 * signm D.row N) :=
    div_nonneg hu.1 (mul_nonneg (by norm_num) (signm_pos D.row hN).le)
  rcases p with ⟨s,Z⟩
  simp only [cut_moving_taper,add_sub_cancel_left,cut_moving_raw_eq,
    smoothExtend_eq_chi_of_nonneg D.hχ ht,cutL,cutEta]

theorem cut_primitive_smooth (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N) :
    ContDiff ℝ 1 (Function.uncurry (cut_primitive D n N)) := by
  unfold cut_primitive cutP Function.uncurry
  refine contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  simp_rw [← cut_moving_taper_eq D n hN i j]
  exact cut_param_offset (cut_moving_taper_regular D hf n hN ha i j) _

end RieszChaos.ProofsB
