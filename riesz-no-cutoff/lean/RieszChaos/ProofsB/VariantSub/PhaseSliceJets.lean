module

public import RieszChaos.ProofsB.VariantSub.JointPicardReg

/-! # Pure phase derivatives of a jointly smooth Picard characteristic -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff

set_option maxHeartbeats 800000 in
theorem variant_phase_slice_jets {J ell k : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)}
    (P : VariantJointPicard J ell T R K A s) (n : ℕ) {p : ParameterSpace ell} (hp : p ∈ s)
    (hReg : P.PathReg n k) :
    let Φ (t : ℝ) := P.φ n p 0 (clampLE T t)
    (∀ t,ContDiff ℝ k (Φ t)) ∧
    (∀ j ≤ k,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (Φ q.1) q.2)) ∧
    ∀ j ≤ k,∀ t z,
      ‖iteratedFDeriv ℝ j (Φ t) z‖ ≤ ‖iteratedFDeriv ℝ j (P.path n 0 (clampLE T t)) (p,z)‖ := by
  intro Φ
  let Q := ParameterSpace ell
  let L := ContinuousLinearMap.inr ℝ Q Phase
  let M := ContinuousLinearMap.snd ℝ Q Phase
  let U (t : ℝ) := P.path n 0 (clampLE T t)
  let V := (fun q : Q×Phase=>(p,0)+q) ⁻¹' (s×ˢ (univ : Set Phase))
  have hV : IsOpen V := (P.s_open.prod isOpen_univ).preimage (continuous_const.add continuous_id)
  let g (t : ℝ) (q : Q×Phase) := U t ((p,0)+q)
  have hg (t : ℝ) : ContDiffOn ℝ k (g t) V :=
    (hReg.2.2.1 t).comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hEqL (z : Phase) : ((p,0):Q×Phase)+L z=(p,z) := by simp [L]
  have hZ (z : Phase) : L z ∈ V := by
    change ((p,0):Q×Phase)+L z ∈ s×ˢ (univ : Set Phase)
    rw [hEqL]
    exact ⟨hp,mem_univ z⟩
  have hpre : L ⁻¹' V=univ := eq_univ_of_forall hZ
  have hEq (t : ℝ) : Φ t=M ∘ (g t ∘ L) := by
    funext z
    change _=(U t (((p,0):Q×Phase)+L z)).2
    rw [hEqL]
    rfl
  have hC (t : ℝ) : ContDiff ℝ k (g t ∘ L) :=
    contDiffOn_univ.mp ((hg t).comp L.contDiff.contDiffOn (hpre ▸ mapsTo_preimage L V))
  have hDer (j : ℕ) (hj : j ≤ k) (t : ℝ) (z : Phase) :
      iteratedFDeriv ℝ j (Φ t) z=M.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ j (U t) (p,z)).compContinuousLinearMap (fun _=>L)) := by
    rw [hEq,M.iteratedFDeriv_comp_left (hC t).contDiffAt (by exact_mod_cast hj)]
    rw [←iteratedFDerivWithin_univ,←hpre,L.iteratedFDerivWithin_comp_right (hg t) hV.uniqueDiffOn
      (hpre ▸ uniqueDiffOn_univ) (hZ z) (by exact_mod_cast hj),iteratedFDerivWithin_of_isOpen j hV (hZ z)]
    unfold g
    rw [iteratedFDeriv_comp_add_left,hEqL]
  refine ⟨fun t=>(hEq t).symm ▸ M.contDiff.comp (hC t),?_,?_⟩
  · intro j hj
    have hc := (hReg.2.2.2 j hj).comp_continuous
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      (fun _=>⟨mem_univ _,hp,mem_univ _⟩)
    simp_rw [hDer j hj]
    exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j=>Phase) (Q×Phase) Phase M).continuous.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL (F:=Q×Phase) (fun _ : Fin j=>L)).continuous.comp hc)
  · intro j hj t z
    rw [hDer j hj]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inr_le_one ℝ Q Phase))

end RieszChaos.ProofsB
