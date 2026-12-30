module

public import RieszChaos.ProofsB.M3.FlowUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped ContDiff

/-- The derivative of a projected flow restricted to a fixed-position slice. -/
theorem mthree_flow_slice_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Phase → Phase} {m k : ℕ} (hF : ContDiff ℝ m F) (hk : k ≤ m)
    (M : Phase →L[ℝ] E) (x v : Pos) :
    let L := ContinuousLinearMap.inr ℝ Pos Pos
    iteratedFDeriv ℝ k (fun w => M (F (x,w))) v =
      M.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ k F (x,v)).compContinuousLinearMap (fun _ => L)) := by
  let L := ContinuousLinearMap.inr ℝ Pos Pos
  let G := fun y : Phase => F (y + (x,0))
  have hG : ContDiff ℝ m G := hF.comp (contDiff_id.add contDiff_const)
  have heq : (fun w => M (F (x,w))) = M ∘ (G ∘ L) := by
    funext w
    simp [G, L, Function.comp_def]
  dsimp only
  rw [heq, M.iteratedFDeriv_comp_left (hG.comp L.contDiff).contDiffAt
    (by exact_mod_cast hk), L.iteratedFDeriv_comp_right hG v (by exact_mod_cast hk)]
  have htranslate : iteratedFDeriv ℝ k G (L v) = iteratedFDeriv ℝ k F (x,v) := by
    simpa [G, L] using (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) k (x, 0) (L v))
  rw [htranslate]

/-- Projected jets on fixed-position slices inherit uniform bounds and joint
continuity in both times and the mark. -/
theorem mthree_flow_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) {m : ℕ} (hm : 1 ≤ m) (M : Phase →L[ℝ] E) :
    (∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ x,
      ContDiff ℝ m (fun w => M (Φ t s (x,w)))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
      ∀ k, 1 ≤ k → k ≤ m → ∀ x v,
        ‖iteratedFDeriv ℝ k (fun w => M (Φ t s (x,w))) v‖ ≤ C) ∧
    (∀ k ≤ m, Continuous (fun p :
      (profileTimeInterval T ×ˢ profileTimeInterval T : Set (ℝ × ℝ)) × Phase =>
        iteratedFDeriv ℝ k (fun w => M (Φ p.1.1.1 p.1.1.2 (p.2.1,w))) p.2.2)) := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, hc⟩ := mthree_flow_uniform hα hf hΦ hm
  let L := ContinuousLinearMap.inr ℝ Pos Pos
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖((0 : Pos), w)‖ ≤ 1 * ‖w‖
    simp [Prod.norm_def]
  refine ⟨?_, ⟨‖M‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩, ?_⟩
  · intro t ht s hs x
    exact M.contDiff.comp ((hcd t ht s hs).comp (contDiff_const.prodMk contDiff_id))
  · intro t ht s hs k hk1 hkm x v
    rw [mthree_flow_slice_deriv (hcd t ht s hs) hkm]
    refine (M.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)).trans
      (hbd t ht s hs k hk1 hkm (x,v))
  · intro k hk
    have hpre := (ContinuousMultilinearMap.continuous_precomp
      (fun _ : Fin k => L)).comp (hc k hk)
    have hpost := M.continuous_postcomp_continuousMultilinearMap.comp hpre
    refine hpost.congr (fun p => ?_)
    simpa only [Function.comp_apply] using
      (mthree_flow_slice_deriv (hcd p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2) hk M p.2.1 p.2.2).symm

end RieszChaos.ProofsB
