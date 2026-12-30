module

public import RieszChaos.ProofsB.Cut.MovingPrimitive
public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem cut_moving_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (f : ℝ → E → Y)
    (h : ContDiff ℝ 1 (Function.uncurry f)) :
    ContDiff ℝ 1 (fun p : ℝ × E => ∫ t in (0:ℝ)..p.1, f t p.2) := by
  have hd (t : ℝ) : Differentiable ℝ (f t) :=
    (h.comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable (by norm_num)
  have h' : ContDiff ℝ 1 (Function.uncurry (fun (p : ℝ × E) y => f p.1 y)) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hj := (h'.fderiv (g := Prod.snd) (n := 0) contDiff_snd (by norm_num)).continuous
  obtain ⟨hc,hf⟩ := cut_moving_vector f h.continuous hd hj
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨_,hc,hf⟩

theorem cut_moving_update (f : ℝ → E → Pos) (z : E → Phase)
    (h : ContDiff ℝ 1 (Function.uncurry f)) (hz : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 (fun p : ℝ × E => integralUpdate (fun t => f t p.2) (z p.2) p.1) := by
  let v := fun t x => velocity (z x) + ∫ u in (0:ℝ)..t, f u x
  have hv : ContDiff ℝ 1 (Function.uncurry v) :=
    (hz.comp contDiff_snd).snd.add (cut_moving_smooth f h)
  exact ((hz.comp contDiff_snd).fst.add (cut_moving_smooth v hv)).prodMk hv

end RieszChaos.ProofsB
