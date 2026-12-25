module

public import RieszChaos.ProofsB.VariantSub.TimedSelfField

/-! # Physical variant field derivatives on a common weighted window -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 800000 in
theorem variant_physical_field_jets (r : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ (f : ℝ → Phase → ℝ) (A : ℕ → ℝ),
      (∀ t,ContDiff ℝ r (f t)) →
      (∀ j ≤ r,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (f q.1) q.2)) →
      (∀ j ≤ r,0 ≤ A j) →
      (∀ j ≤ r,∀ t z,japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖ ≤ A j) →
      let E := variantRieszField α ρ χ f
      (∀ t,ContDiff ℝ r (E t)) ∧
      (∀ j ≤ r,Continuous (fun q : ℝ×Pos=>iteratedFDeriv ℝ j (E q.1) q.2)) ∧
      ∀ j ≤ r,∀ t x,‖iteratedFDeriv ℝ j (E t) x‖ ≤ C*A j := by
  obtain ⟨C,hC,H⟩ := variant_timed_selfField_jets r
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hα₂ hρ f A hcd hcont hA hbound E
  let P := ContinuousLinearMap.snd ℝ Pos Phase
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ Pos Phase
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  have hD (j : ℕ) (hj : j ≤ r) (t : ℝ) (z : Pos×Phase) :
      iteratedFDeriv ℝ j (fun q : Pos×Phase=>f t q.2) z =
        (iteratedFDeriv ℝ j (f t) z.2).compContinuousLinearMap (fun _=>P) :=
    P.iteratedFDeriv_comp_right (hcd t) z (by exact_mod_cast hj)
  have hN (j : ℕ) (hj : j ≤ r) (t : ℝ) (z : Pos×Phase) :
      ‖iteratedFDeriv ℝ j (fun q : Pos×Phase=>f t q.2) z‖  ≤  ‖iteratedFDeriv ℝ j (f t) z.2‖ := by
    rw [hD j hj]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>hP)))
  have hDc (j : ℕ) (hj : j ≤ r) :
      Continuous (fun q : ℝ×(Pos×Phase)=>iteratedFDeriv ℝ j (fun z : Pos×Phase=>f q.1 z.2) q.2) := by
    simp_rw [hD j hj]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j=>P)).continuous.comp
      ((hcont j hj).comp (continuous_fst.prodMk continuous_snd.snd))
  have hF := H hχ hα hα₂ hρ (univ : Set Pos) isOpen_univ (fun _ t=>f t) A
    (fun t=>((hcd t).comp P.contDiff).contDiffOn)
    (fun j hj=>(hDc j hj).continuousOn) hA (fun j hj t z _=>
      (mul_le_mul_of_nonneg_left (hN j hj t z) (by positivity [japaneseBracket_pos z.2])).trans (hbound j hj t z.2))
  let G (t : ℝ) (p : Pos×Pos) := E t p.2
  have hG (t : ℝ) : ContDiff ℝ r (G t) := by
    have hh := hF.1 t
    rwa [univ_prod_univ,contDiffOn_univ] at hh
  have hGj (j : ℕ) (hj : j ≤ r) :
      Continuous (fun q : ℝ×(Pos×Pos)=>iteratedFDeriv ℝ j (G q.1) q.2) := by
    have hh := hF.2.1 j hj
    rwa [univ_prod_univ,univ_prod_univ,continuousOn_univ] at hh
  have hEeq (t : ℝ) : E t=G t ∘ I := rfl
  have hEq (j : ℕ) (hj : j ≤ r) (t : ℝ) (x : Pos) :
      iteratedFDeriv ℝ j (E t) x =
        (iteratedFDeriv ℝ j (G t) (0,x)).compContinuousLinearMap (fun _=>I) := by
    rw [hEeq]
    exact I.iteratedFDeriv_comp_right (hG t) x (by exact_mod_cast hj)
  refine ⟨fun t=>(hEeq t).symm ▸ (hG t).comp I.contDiff,?_,?_⟩
  · intro j hj
    simp_rw [hEq j hj]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j=>I)).continuous.comp
      ((hGj j hj).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  · intro j hj t x
    rw [hEq j hj]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>hI))).trans
      (hF.2.2 j hj t (0,x) (mem_univ _))

end RieszChaos.ProofsB
