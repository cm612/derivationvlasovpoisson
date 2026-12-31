module

public import RieszChaos.ProofsB.Cut.MixJetFlow
public import RieszChaos.ProofsB.Cut.MixJetPointShell
public import RieszChaos.ProofsB.Cut.MixJetShellField

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped ContDiff BigOperators

private theorem cut_mix_flow_proj_bound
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
theorem cut_mix_flow_shell_jets (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hJ : JetH unitW 0 4 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)))
    {η : ℝ}
    (hs : ∃ S ≥ 0, ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 3 (D.a N t) ∧ ∀ m ≤ 3, ∀ z,
        ‖iteratedFDeriv ℝ m (D.a N t) z‖ ≤ S*(N:ℝ)^η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N ≥ 2, ∀ r : ℝ, 0 < r →
      ∀ s ∈ Icc (0 : ℝ) D.T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x y : Pos,
      let a := fun q : Pos × Pos => D.flow.Φ (s+u) s (x,q.1)
      let b := fun q : Pos × Pos => D.flow.Φ (s+u) s (y,q.2)
      let K := fun q => shellSymmetrisedKernel D.α D.χ r (D.F N) (s+u) (a q) (b q)
      ContDiff ℝ 3 K ∧ ∀ k ≤ 3, ∀ q,
        ‖iteratedFDeriv ℝ k K q‖ ≤
          (B*(N:ℝ)^η) * ((r + u) / r) ^ k *
            (r ^ (-D.α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0) + r ^ (3 - D.α)) := by
  obtain ⟨S,hS,hscore⟩ := hs
  obtain ⟨F,hF,hfield⟩ := cut_mix_shell_field_jets D hm
  obtain ⟨hcd, ⟨C, hC, hbd⟩, -⟩ :=
    cut_mix_flow_slice_of_field D (m := 4) (by omega) hJ (ContinuousLinearMap.id ℝ Phase)
  obtain ⟨B, hB, hpos⟩ := cut_mix_flow_position_of_field D (m := 4) (by omega) hJ
  obtain ⟨J,hJ₀,hpoint⟩ :=
    cut_mix_point_shell_jets (E := Pos × Pos) (α := D.α) D.hχ (hC.trans (le_max_left C B)) hF
  refine ⟨J*S,by positivity,?_⟩
  intro N hN
  intro r hr s hs u hu x y
  dsimp only
  have hs' : s ∈ profileTimeInterval D.T := mem_profileTimeInterval_of_mem_Icc D.hT.le hs
  have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu.2⟩
  let L₁ := ContinuousLinearMap.fst ℝ Pos Pos
  let L₂ := ContinuousLinearMap.snd ℝ Pos Pos
  have hmap (z : Pos) : ContDiff ℝ 3 (fun v => D.flow.Φ (s+u) s (z,v)) :=
    (hcd (s+u) ht s hs' z).of_le (by norm_num)
  have hL₁ : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    simp [L₁, Prod.norm_def]
  have hL₂ : ‖L₂‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    simp [L₂, Prod.norm_def]
  have hfull (z : Pos) (L : Pos × Pos →L[ℝ] Pos) (hL : ‖L‖ ≤ 1) (q : Pos × Pos)
      (j : ℕ) (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j ((fun v => D.flow.Φ (s+u) s (z,v)) ∘ L) q‖ ≤ max C B :=
    (cut_mix_flow_proj_bound (hmap z) hj₃ L hL q).trans
      ((hbd (s+u) ht s hs' j hj₁ (by omega) z (L q)).trans (le_max_left _ _))
  have hposition (z : Pos) (L : Pos × Pos →L[ℝ] Pos) (hL : ‖L‖ ≤ 1) (q : Pos × Pos)
      (j : ℕ) (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j ((fun v => (D.flow.Φ (s+u) s (z,v)).1) ∘ L) q‖ ≤ max C B * u :=
    (cut_mix_flow_proj_bound (contDiff_fst.comp (hmap z)) hj₃ L hL q).trans
      ((hpos s hs u hu j hj₁ (by omega) z (L q)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1))
  have hsScore := hscore N hN (s+u) ht
  rw [ha N] at hsScore
  have hxy (q : Pos × Pos) := hpoint (D.F N) (s+u) (S*(N:ℝ)^η)
    (by positivity) hsScore (fun r hr => hfield N (by omega) r hr (s+u) ht) r u hr hu.1
    ((fun v => D.flow.Φ (s+u) s (x,v)) ∘ L₁) ((fun v => D.flow.Φ (s+u) s (y,v)) ∘ L₂) q
    ((hmap x).comp L₁.contDiff) ((hmap y).comp L₂.contDiff)
    (hfull x L₁ hL₁ q) (hfull y L₂ hL₂ q) (hposition x L₁ hL₁ q) (hposition y L₂ hL₂ q)
  have e₁ (q : Pos × Pos) : L₁ q = q.1 := rfl
  have e₂ (q : Pos × Pos) : L₂ q = q.2 := rfl
  exact ⟨(hxy (0,0)).1, fun k hk q => by
    simpa only [mul_assoc,Function.comp_apply,e₁,e₂] using (hxy q).2 k hk⟩

end RieszChaos.ProofsB
