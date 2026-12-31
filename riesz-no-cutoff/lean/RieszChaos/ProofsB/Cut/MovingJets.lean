module

public import RieszChaos.ProofsB.Cut.MovingDifference
public import RieszChaos.ProofsB.Cut.MovingRules
public import RieszChaos.ProofsB.Cut.MovingRaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem cut_param_bounded_second {f : ℝ → X → Y}
    (hc : Continuous (Function.uncurry f)) (hd : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (f t))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t z, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ B) :
    CutParam f := by
  have hdiff (t) := (hd t).differentiable (by simp)
  refine ⟨hc,hdiff,cut_param_derivative hc hdiff hB ?_⟩
  intro t x y
  have hder : Differentiable ℝ (fderiv ℝ (f t)) :=
    ((hd t).fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have hbound (z : X) (_ : z ∈ (univ : Set X)) : ‖fderiv ℝ (fderiv ℝ (f t)) z‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb t z
  exact (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hder z) hbound (mem_univ y) (mem_univ x)

theorem cut_moving_schwartz {T : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T)
    (hc : ContinuousOn (Function.uncurry f) (profileTimeInterval T ×ˢ univ))
    (h : UniformSchwartz T f) :
    let F := fun t => f (flowClamp T t)
    CutParam F ∧ CutParam (fun t => fderiv ℝ (F t)) := by
  intro F
  have hF (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (F t) :=
    h.contDiff _ (flowClamp_mem hT t)
  have hFc : Continuous (Function.uncurry F) :=
    hc.comp_continuous (((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨flowClamp_mem hT _,mem_univ _⟩)
  obtain ⟨B,hB,hb⟩ := h.bound 2 0
  obtain ⟨C,hC,hc'⟩ := h.bound 3 0
  have hp : CutParam F := cut_param_bounded_second hFc hF hB (fun t z => by
    simpa only [pow_zero,one_mul] using hb _ (flowClamp_mem hT t) z)
  refine ⟨hp,cut_param_bounded_second hp.der (fun t => (hF t).fderiv_right ?_) hC ?_⟩
  · simp
  intro t z
  rw [norm_iteratedFDeriv_fderiv]
  simpa only [pow_zero,one_mul] using hc' _ (flowClamp_mem hT t) z

end RieszChaos.ProofsB
