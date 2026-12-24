module
public import ChaosF.Section6.Proofs.FrozenMeanLocalizedDensity

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
open CoulombCutoff (Pos)
open scoped NNReal

/-- A pushed bump is zero on the collar between the image of the
unit support and the boundary of the common inverse domain. -/
theorem frozen_push_density_collar (φ : Pos → Pos) (c : Pos)
    (hφ : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/8:ℝ≥0))
    (hc : dist (φ 0) c≤1/8) (b : Pos → ℝ) (hb : ∀ x, 1<‖x‖ → b x=0)
    {y : Pos} (hy : y∈ball c 2) (houter : y∉ball c (3/2)) :
    frozenPushDensity φ (ball (0:Pos) 3) b y=0 := by
  let S := ball (0:Pos) 3
  let e : Pos ≃L[ℝ] Pos := ContinuousLinearEquiv.refl ℝ Pos
  have hn : (1/8:ℝ≥0) < ‖(e.symm : Pos →L[ℝ] Pos)‖₊⁻¹ := by
    norm_num [e,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnNorm_id]
  let g := hφ.toOpenPartialHomeomorph φ S (f' := e) (Or.inr hn) isOpen_ball
  have hinj : InjOn φ S := g.injOn
  obtain ⟨x,hx,rfl⟩ := frozen_map_covers_inner_ball φ c hφ hc hy
  have hxb : 1 < ‖x‖ := by
    by_contra! h
    exact houter (frozen_map_small_support φ c hφ hc (mem_image_of_mem _ (by
      simpa [mem_closedBall,dist_zero_right] using h)))
  unfold frozenPushDensity
  dsimp only
  rw [hinj.leftInvOn_invFunOn hx,hb x hxb,zero_div]

/-- The zero extension preserves differentiability and every derivative
bound because the density vanishes on an open collar. -/
theorem frozen_collar_extension (c : Pos) (d : Pos → ℝ) (n : ℕ) (B : ℝ) (hB : 0≤B)
    (hd : ContDiffOn ℝ n d (ball c 2))
    (hzero : ∀ x∈ball c 2, x∉ball c (3/2) → d x=0)
    (hjet : ∀ x∈ball c 2, ‖iteratedFDeriv ℝ n d x‖≤B) :
    ContDiff ℝ n ((ball c 2).indicator d) ∧
      ∀ x, ‖iteratedFDeriv ℝ n ((ball c 2).indicator d) x‖≤B := by
  let f := (ball c 2).indicator d
  have hins (x : Pos) (hx : x∈ball c 2) : f =ᶠ[nhds x] d := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact indicator_of_mem hy d
  have hout (x : Pos) (hx : x∉ball c 2) : f =ᶠ[nhds x] (fun _ => 0) := by
    have hx' : x ∈ (closedBall c (3/2))ᶜ := by
      intro hx'
      exact hx (mem_ball.mpr ((mem_closedBall.mp hx').trans_lt (by norm_num)))
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    by_cases h : y∈ball c 2
    · exact (indicator_of_mem h d).trans (hzero y h
        (fun hh => hy (ball_subset_closedBall hh)))
    · exact indicator_of_notMem h d
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),fun x => ?_⟩
  · by_cases hx : x∈ball c 2
    · exact (hd.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq (hins x hx)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hout x hx)
  · by_cases hx : x∈ball c 2
    · rw [((hins x hx).iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
      exact hjet x hx
    · rw [((hout x hx).iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
      simpa using hB

end ChaosF.S6
