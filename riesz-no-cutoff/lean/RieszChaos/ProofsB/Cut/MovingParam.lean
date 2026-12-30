module

public import RieszChaos.ProofsB.Cut.MovingPrimitive

@[expose] public section
namespace RieszChaos.ProofsB

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Joint continuity of the function and of its phase derivative.
The first argument is the absolute time of a symbol evaluation. -/
structure CutParam (f : ℝ → X → Y) : Prop where
  cont : Continuous (Function.uncurry f)
  diff : ∀ t, Differentiable ℝ (f t)
  der : Continuous (fun p : ℝ × X => fderiv ℝ (f p.1) p.2)

theorem cut_param_smooth {f : ℝ → X → Y} (h : ContDiff ℝ 1 (Function.uncurry f)) :
    CutParam f := by
  have h' : ContDiff ℝ 1 (Function.uncurry (fun (p : ℝ × X) y => f p.1 y)) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ⟨h.continuous,fun t =>
    (h.comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable (by norm_num),
    (h'.fderiv (g := Prod.snd) (n := 0) contDiff_snd (by norm_num)).continuous⟩

theorem cut_param_comp {f : ℝ → X → Y} {g : ℝ → Y → Z} (hf : CutParam f) (hg : CutParam g) :
    CutParam (fun t x => g t (f t x)) := by
  refine ⟨hg.cont.comp (continuous_fst.prodMk hf.cont),fun t => (hg.diff t).comp (hf.diff t),?_⟩
  have he : (fun p : ℝ × X => fderiv ℝ (fun x => g p.1 (f p.1 x)) p.2) =
      fun p => (fderiv ℝ (g p.1) (f p.1 p.2)).comp (fderiv ℝ (f p.1) p.2) :=
    funext fun p => fderiv_comp _ (hg.diff _ _) (hf.diff _ _)
  rw [he]
  exact (hg.der.comp (continuous_fst.prodMk hf.cont)).clm_comp hf.der

theorem cut_param_pair {f : ℝ → X → Y} {g : ℝ → X → Z} (hf : CutParam f) (hg : CutParam g) :
    CutParam (fun t x => (f t x, g t x)) := by
  refine ⟨hf.cont.prodMk hg.cont,fun t => (hf.diff t).prodMk (hg.diff t),?_⟩
  have he : (fun p : ℝ × X => fderiv ℝ (fun x => (f p.1 x,g p.1 x)) p.2) =
      fun p => (fderiv ℝ (f p.1) p.2).prod (fderiv ℝ (g p.1) p.2) :=
    funext fun p => ((hf.diff _ _).hasFDerivAt.prodMk (hg.diff _ _).hasFDerivAt).fderiv
  rw [he]
  exact (ContinuousLinearMap.prodL ℝ).continuous.comp (hf.der.prodMk hg.der)

end RieszChaos.ProofsB
