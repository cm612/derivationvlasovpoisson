module

public import RieszChaos.ProofsB.InfoData.PerturbRescaledJetExtract

/-! # Fixing the active parameter does not amplify any phase derivative -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem fixed_oscillatory_phase_slice {ell : ℕ} {s : Set (ParameterSpace ell)} {D : ℝ}
    (hs : IsOpen s) (hD : 0≤D)
    (g : (ParameterSpace ell×Phase)→(ParameterSpace ell×Phase))
    (hReg : ContDiffOn ℝ 4 g (s×ˢ (univ : Set Phase)))
    (hBound : ∀ j : ℕ,1≤j→j≤4→∀ q∈s×ˢ (univ : Set Phase),‖iteratedFDeriv ℝ j g q‖≤D^j)
    (p : ParameterSpace ell) (hp : p∈s) :
    ContDiff ℝ 4 (fun z=>(g (p,z)).2) ∧
      ∀ j : ℕ,1≤j→j≤4→∀ z,‖iteratedFDeriv ℝ j (fun z=>(g (p,z)).2) z‖≤D^j := by
  let V := ParameterSpace ell×Phase
  let L : Phase→L[ℝ] V := ContinuousLinearMap.inr ℝ (ParameterSpace ell) Phase
  let R : V→L[ℝ] Phase := ContinuousLinearMap.snd ℝ (ParameterSpace ell) Phase
  let b : V := (p,0)
  let U : Set V := (fun w : V=>b+w) ⁻¹' (s×ˢ (univ : Set Phase))
  let f (w : V) := g (b+w)
  have hU : IsOpen U := (hs.prod isOpen_univ).preimage (continuous_const.add continuous_id)
  have hEq (z : Phase) : b+L z=(p,z) := by change (p,(0:Phase))+(0,z)=(p,z); simp
  have hpre : L ⁻¹' U=univ := by ext z; change b+L z∈s×ˢ (univ : Set Phase) ↔ z∈univ; rw [hEq]; exact ⟨fun _=>mem_univ _,fun _=>⟨hp,mem_univ _⟩⟩
  have hf : ContDiffOn ℝ 4 f U :=
    hReg.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hc : ContDiff ℝ 4 (f ∘ L) := contDiffOn_univ.mp
    (hf.comp L.contDiff.contDiffOn (hpre ▸ mapsTo_preimage L U))
  have hSlice : (fun z=>(g (p,z)).2)=R ∘ (f ∘ L) := funext fun z=>by
    change (g (p,z)).2=(g (b+L z)).2
    rw [hEq]
  refine ⟨hSlice.symm ▸ R.contDiff.comp hc,?_⟩
  intro j hj hj₄ z
  have hz : L z∈U := by rw [←mem_preimage,hpre]; exact mem_univ _
  have hz' : b+L z∈s×ˢ (univ : Set Phase) := hz
  rw [hSlice,R.iteratedFDeriv_comp_left hc.contDiffAt (by exact_mod_cast hj₄)]
  rw [←iteratedFDerivWithin_univ,←hpre,
    L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn (hpre ▸ uniqueDiffOn_univ) hz (by exact_mod_cast hj₄),
    iteratedFDerivWithin_of_isOpen j hU hz]
  unfold f
  rw [iteratedFDeriv_comp_add_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖((0:ParameterSpace ell),z)‖≤1*‖z‖
    simp [Prod.norm_def]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hL) |>.trans (hBound j hj hj₄ _ hz')

end RieszChaos.ProofsB
