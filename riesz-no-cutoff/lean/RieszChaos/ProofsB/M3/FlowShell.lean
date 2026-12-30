module

public import RieszChaos.ProofsB.M3.FlowPosition
public import RieszChaos.ProofsB.M3.PointSym

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped ContDiff BigOperators

private theorem mthree_flow_proj_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Pos → E} {m k : ℕ} (hG : ContDiff ℝ m G) (hk : k ≤ m)
    (L : Pos × Pos →L[ℝ] Pos) (hL : ‖L‖ ≤ 1) (q : Pos × Pos) :
    ‖iteratedFDeriv ℝ k (G ∘ L) q‖ ≤ ‖iteratedFDeriv ℝ k G (L q)‖ := by
  rw [L.iteratedFDeriv_comp_right hG q (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg L) hL (n := k)
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

/-- Joint velocity jets of the two-mark shell after transporting both marks by
the same Vlasov frame. -/
theorem mthree_flow_shell_jets
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y : Pos,
      let a := fun q : Pos × Pos => Φ (s+u) s (x,q.1)
      let b := fun q : Pos × Pos => Φ (s+u) s (y,q.2)
      let K := fun q => shellSymmetrisedKernel α χ r f (s+u) (a q) (b q)
      ContDiff ℝ 3 K ∧ ∀ k ≤ 3, ∀ q,
        ‖iteratedFDeriv ℝ k K q‖ ≤
          D * ((r + u) / r) ^ k *
            (r ^ (-α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) + r ^ (3 - α)) := by
  obtain ⟨hcd, ⟨C, hC, hbd⟩, -⟩ :=
    mthree_flow_slice hα hf hΦ (m := 3) (by omega) (ContinuousLinearMap.id ℝ Phase)
  obtain ⟨B, hB, hpos⟩ := mthree_flow_position hα hf hΦ (m := 3) (by omega)
  obtain ⟨D, hD, hpoint⟩ :=
    mthree_point_shell_jets (E := Pos × Pos) hf hχ (hC.trans (le_max_left C B))
  refine ⟨D, hD, ?_⟩
  intro r hr s hs u hu x y
  dsimp only
  have hs' : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hf.hT.le hs
  have ht : s+u ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu.2⟩
  let L₁ := ContinuousLinearMap.fst ℝ Pos Pos
  let L₂ := ContinuousLinearMap.snd ℝ Pos Pos
  have hmap (z : Pos) : ContDiff ℝ 3 (fun v => Φ (s+u) s (z,v)) :=
    hcd (s+u) ht s hs' z
  have hL₁ : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    simp [L₁, Prod.norm_def]
  have hL₂ : ‖L₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    simp [L₂, Prod.norm_def]
  have hfull (z : Pos) (L : Pos × Pos →L[ℝ] Pos) (hL : ‖L‖ ≤ 1) (q : Pos × Pos)
      (j : ℕ) (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j ((fun v => Φ (s+u) s (z,v)) ∘ L) q‖ ≤ max C B :=
    (mthree_flow_proj_bound (hmap z) hj₃ L hL q).trans
      ((hbd (s+u) ht s hs' j hj₁ hj₃ z (L q)).trans (le_max_left _ _))
  have hposition (z : Pos) (L : Pos × Pos →L[ℝ] Pos) (hL : ‖L‖ ≤ 1) (q : Pos × Pos)
      (j : ℕ) (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j ((fun v => (Φ (s+u) s (z,v)).1) ∘ L) q‖ ≤ max C B * u :=
    (mthree_flow_proj_bound (contDiff_fst.comp (hmap z)) hj₃ L hL q).trans
      ((hpos s hs u hu j hj₁ hj₃ z (L q)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1))
  have hxy (q : Pos × Pos) := hpoint r u (s+u) hr hu.1 ht
    ((fun v => Φ (s+u) s (x,v)) ∘ L₁) ((fun v => Φ (s+u) s (y,v)) ∘ L₂) q
    ((hmap x).comp L₁.contDiff) ((hmap y).comp L₂.contDiff)
    (hfull x L₁ hL₁ q) (hfull y L₂ hL₂ q) (hposition x L₁ hL₁ q) (hposition y L₂ hL₂ q)
  exact ⟨(hxy (0,0)).1, fun k hk q => (hxy q).2 k hk⟩

end RieszChaos.ProofsB
