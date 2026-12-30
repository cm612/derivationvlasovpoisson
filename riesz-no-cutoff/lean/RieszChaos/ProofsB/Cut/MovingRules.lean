module

public import RieszChaos.ProofsB.Cut.MovingParam
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace RieszChaos.ProofsB

variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem cut_param_map {f : ℝ → X → Y} (hf : CutParam f) {g : Y → Z} (hg : ContDiff ℝ 1 g) :
    CutParam (fun t x => g (f t x)) :=
  cut_param_comp hf (g := fun _ => g) (cut_param_smooth (hg.comp contDiff_snd))

theorem cut_param_map₂ {f : ℝ → X → Y} {g : ℝ → X → Z} (hf : CutParam f)
    (hg : CutParam g) (h : Y × Z → W) (hh : ContDiff ℝ 1 h) :
    CutParam (fun t x => h (f t x,g t x)) :=
  cut_param_map (cut_param_pair hf hg) hh

theorem cut_param_mul {f g : ℝ → X → ℝ} (hf : CutParam f) (hg : CutParam g) :
    CutParam (fun t x => f t x * g t x) :=
  cut_param_map₂ hf hg (fun p => p.1 * p.2) (contDiff_fst.mul contDiff_snd)

theorem cut_param_sub {f g : ℝ → X → Y} (hf : CutParam f) (hg : CutParam g) :
    CutParam (fun t x => f t x - g t x) :=
  cut_param_map₂ hf hg (fun p => p.1 - p.2) (contDiff_fst.sub contDiff_snd)

end RieszChaos.ProofsB
