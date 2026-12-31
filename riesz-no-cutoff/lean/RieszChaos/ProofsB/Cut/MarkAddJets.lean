module

public import RieszChaos.ProofsB.Mid.MidE2MarkedEval
public import RieszChaos.ProofsB.Mid.MidRieszVector

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ContDiff

/-- The two one-mark projections and the constant left by separate
centring of a pair primitive. -/
noncomputable def cut_mark_add (p : Phase → Phase → ℝ) (a b : Phase → ℝ) (c : ℝ)
    (i j : Phase) : ℝ :=
  p i j+a i+b j+c

noncomputable def cut_mark_velocity (a : Phase → ℝ) (z : Phase) : Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun v : Pos => a (z.1,v)) z.2

noncomputable def cut_mark_spatial (a : Phase → ℝ) (z : Phase) : Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun x : Pos => a (x,z.2)) z.1

theorem cut_mark_add_gradient (p : Phase → Phase → ℝ) (a b : Phase → ℝ) (c : ℝ)
    (sourceJ : Bool) (i j : Phase)
    (hp₁ : DifferentiableAt ℝ (fun v : Pos => p (i.1,v) j) i.2)
    (hp₂ : DifferentiableAt ℝ (fun v : Pos => p i (j.1,v)) j.2)
    (ha : DifferentiableAt ℝ (fun v : Pos => a (i.1,v)) i.2)
    (hb : DifferentiableAt ℝ (fun v : Pos => b (j.1,v)) j.2) :
    midMarkedGradient (cut_mark_add p a b c) sourceJ i j =
      midMarkedGradient p sourceJ i j +
        if sourceJ then cut_mark_velocity b j else cut_mark_velocity a i := by
  cases sourceJ
  · simp only [midMarkedGradient,Bool.false_eq_true,ite_false,cut_mark_add,cut_mark_velocity]
    have hd := (((hp₁.hasFDerivAt.add ha.hasFDerivAt).add
      (hasFDerivAt_const (b j) i.2)).add (hasFDerivAt_const c i.2))
    simpa only [Pi.add_def,add_zero] using hd.fderiv
  · simp only [midMarkedGradient,ite_true,cut_mark_add,cut_mark_velocity]
    have hd := (((hp₂.hasFDerivAt.add (hasFDerivAt_const (a i) j.2)).add
      hb.hasFDerivAt).add (hasFDerivAt_const c j.2))
    simpa only [Pi.add_def,add_zero] using hd.fderiv

theorem cut_mark_add_spatial (p : Phase → Phase → ℝ) (a b : Phase → ℝ) (c : ℝ)
    (i j : Phase)
    (hp : DifferentiableAt ℝ (fun x : Pos => p (x,i.2) j) i.1)
    (ha : DifferentiableAt ℝ (fun x : Pos => a (x,i.2)) i.1) :
    fderiv ℝ (fun x : Pos => cut_mark_add p a b c (x,i.2) j) i.1 =
      fderiv ℝ (fun x : Pos => p (x,i.2) j) i.1 + cut_mark_spatial a i := by
  have hd := (((hp.hasFDerivAt.add ha.hasFDerivAt).add
    (hasFDerivAt_const (b j) i.1)).add (hasFDerivAt_const c i.1))
  simpa only [Pi.add_def,add_zero,cut_mark_add,cut_mark_spatial] using hd.fderiv

/-- In the unshifted mark, differentiating an added term of the other
mark gives no contribution. The two derivatives on the same mark
give exactly the corresponding one-mark derivatives. -/
theorem cut_mark_add_velocity_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g a : Pos → E} {b : E} (hg : ContDiff ℝ 2 g) (ha : ContDiff ℝ 2 a) (v : Pos) :
    let F := fun w => g w+a w+b
    fderiv ℝ F v = fderiv ℝ g v+fderiv ℝ a v ∧
    fderiv ℝ (fderiv ℝ F) v = fderiv ℝ (fderiv ℝ g) v + fderiv ℝ (fderiv ℝ a) v := by
  intro F
  have hg₁ := hg.differentiable (by norm_num)
  have ha₁ := ha.differentiable (by norm_num)
  have he (w : Pos) : fderiv ℝ F w = fderiv ℝ g w+fderiv ℝ a w := by
    have hd := (((hg₁ w).hasFDerivAt.add (ha₁ w).hasFDerivAt).add (hasFDerivAt_const b w))
    simpa only [F,Pi.add_def,add_zero] using hd.fderiv
  refine ⟨he v,?_⟩
  rw [funext he]
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  have ha₂ := (ha.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  exact (hg₂.hasFDerivAt.add ha₂.hasFDerivAt).fderiv

/-- The first-mark mean of the gradient changes by the gradient of the
added first-mark projection. In particular, a size bound does not
preserve the outer row's zero-mean identity. -/
theorem cut_mark_add_gradient_mean (p : Phase → Phase → ℝ) (a b : Phase → ℝ) (c : ℝ)
    {μ : Measure Phase} [IsProbabilityMeasure μ] (i : Phase)
    (hp₁ : ∀ j, DifferentiableAt ℝ (fun v : Pos => p (i.1,v) j) i.2)
    (hp₂ : ∀ j : Phase, DifferentiableAt ℝ (fun v : Pos => p i (j.1,v)) j.2)
    (ha : DifferentiableAt ℝ (fun v : Pos => a (i.1,v)) i.2)
    (hb : ∀ j : Phase, DifferentiableAt ℝ (fun v : Pos => b (j.1,v)) j.2)
    (hi : Integrable (fun j => midRieszCLM (midMarkedGradient p false i j)) μ) :
    (∫ j, midRieszCLM (midMarkedGradient (cut_mark_add p a b c) false i j) ∂μ) =
      (∫ j, midRieszCLM (midMarkedGradient p false i j) ∂μ)+midRieszCLM (cut_mark_velocity a i) := by
  have he (j : Phase) :
      midRieszCLM (midMarkedGradient (cut_mark_add p a b c) false i j) =
        midRieszCLM (midMarkedGradient p false i j)+midRieszCLM (cut_mark_velocity a i) := by
    rw [cut_mark_add_gradient p a b c false i j (hp₁ j) (hp₂ j) ha (hb j),map_add]
    rfl
  calc
    _ = ∫ j, midRieszCLM (midMarkedGradient p false i j)+midRieszCLM (cut_mark_velocity a i) ∂μ :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [integral_add hi (integrable_const _),integral_const]
      simp

end RieszChaos.ProofsB
