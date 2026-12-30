module

public import RieszChaos.ProofsB.Cut.MovingScore
public import RieszChaos.ProofsB.Cut.MovingFlow
public import RieszChaos.ProofsB.Cut.MovingTaper
public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_moving_polynomial {T : ℝ} {a : ℝ → Phase → Pos} (hT : 0 < T)
    (ha : UniformPolynomialSymbolBounds T a) :
    CutParam (fun t => a (flowClamp T t)) := by
  let L := fun p : ℝ × Phase => (flowClamp T p.1,p.2)
  have hc : Continuous L := ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hm : ∀ p, L p ∈ profileTimeInterval T ×ˢ (univ : Set Phase) :=
    fun p => ⟨flowClamp_mem hT _,mem_univ _⟩
  refine ⟨ha.continuous.comp_continuous hc hm,
    fun t => (ha.smooth _ (flowClamp_mem hT t)).differentiable (by simp),?_⟩
  have h1 := (ha.continuous_iteratedFDeriv 1 one_pos).comp_continuous hc hm
  have h2 := (continuousMultilinearCurryFin1 ℝ Phase Pos).continuous.comp h1
  refine h2.congr fun p => ?_
  apply ContinuousLinearMap.ext
  intro v
  exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := a (flowClamp T p.1)) (x := p.2) (m := fun _ => v)

theorem cut_moving_ordinary_symbol (D : CutTrial) (hD : cut_forest_ordinary D) (N : ℕ) :
    cut_moving_symbol D N := by
  unfold cut_moving_symbol
  rcases hD with h|⟨_,_,a,ha,he⟩
  · rw [h.2.2 N]
    exact cut_moving_score D.hT h.1.toBaseProfile.classical.contDiffOn.continuousOn
      h.1.toBaseProfile.schwartz h.1.toBaseProfile.positive
  · rw [he N]
    exact cut_moving_polynomial D.hT ha

theorem cut_primitive_ordinary (D : CutTrial) (hD : cut_forest_ordinary D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ 1 (Function.uncurry (cut_primitive D n N)) :=
  cut_primitive_smooth D (cut_flow_smooth_base D (cut_forest_base hD).1) n hN
    (cut_moving_ordinary_symbol D hD N)

end RieszChaos.ProofsB
